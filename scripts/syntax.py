"""Recognize the syntax of an ontology document and read it.

RDF/XML and Turtle (with N-Triples) give triples for owl.problem; OWL/XML, Manchester and
functional syntax give the parse tree of functional.parse for functional.problem."""
import re
import xml.etree.ElementTree as ET

import functional
import manchester
import owlxml
import rdfxml
import turtle
from rdfxml import OWL, Unsupported

TRIPLES = ("rdfxml", "turtle")


def sniff(data):
    """One of rdfxml, owlxml, turtle, functional, manchester."""
    text = data.decode("utf-8", "replace") if isinstance(data, bytes) else data
    text = text.lstrip("\ufeff")
    body = re.sub(r"\A(?:\s+|#[^\n]*\n|//[^\n]*\n)*", "", text)
    if re.match(r"(?:Prefix|Ontology)\s*\(", body):
        return "functional"
    if re.match(r"(?:Prefix|Ontology)\s*:", body):
        return "manchester"
    if body.startswith("<"):
        try:
            root = ET.fromstring(data if isinstance(data, bytes) else data.encode())
        except ET.ParseError:
            return "turtle"  # N-Triples or Turtle that starts with an IRI
        # The OWL/XML root is owl:Ontology with capitalized children (Prefix, Declaration, ...);
        # an RDF/XML typed node owl:Ontology has properties, which are not capitalized.
        if root.tag == "{%s}Ontology" % OWL and (
                root.get("ontologyIRI") is not None or not len(root)
                or any(c.tag.startswith("{%s}" % OWL) and c.tag[len(OWL) + 2:][:1].isupper() for c in root)):
            return "owlxml"
        return "rdfxml"
    return "turtle"


def triples(data, iri, kind=None):
    kind = kind or sniff(data)
    if kind == "rdfxml":
        return rdfxml.read(data, iri)
    if kind == "turtle":
        return turtle.read(data, iri)
    raise Unsupported(kind + " document where RDF is needed")


def tree(data, iri, kind=None):
    kind = kind or sniff(data)
    if kind == "owlxml":
        return owlxml.read(data, iri)
    if kind == "manchester":
        return manchester.read(data)
    if kind == "functional":
        return functional.parse(data.decode() if isinstance(data, bytes) else data)
    raise Unsupported(kind + " document where an OWL structure is needed")
