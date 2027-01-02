# Dali Reasoner

**Ein Reasoner für OWL-Beschreibungslogiken, geschrieben in Lean 4: Jede Ja- oder Nein-Antwort kommt mit
einem Beweis oder einem geprüften Gegenmodell.**

[English README](README.md) · [中文说明](README.zh.md) · [Tutorial (en/zh)](docs/tutorial.md) ·
[Kurs über Reasoner-Optimierung (en/zh)](https://dali.baojie.dev)

> Stand: Vorabversion, v0.76.0. OWL 2 DL (SROIQ(D) mit Schlüsseln) in allen fünf OWL-2-Syntaxen.
> Die Suche kann unentschieden bleiben. Aus einem internen Prototyp übernommen, die
> Geschichte bleibt erhalten.

## Warum „Dali“

Dali steht für **D**eskriptionslogik-**A**gent, **l**ückenlos **i**nspiziert. Der Agent ist ein Reasoner,
der eine Antwort nur gibt, wenn er zeigen kann, warum sie stimmt: als Beweis, den der Lean-Kernel prüft,
oder als endliches Gegenmodell, das der Prüfer akzeptiert hat.

Der englische Name steht für *Description Agent for Logical Inference*, auf Deutsch etwa
*Beschreibungs-Agent für logisches Schließen*. (Das [englische README](README.md) und das
[chinesische](README.zh.md) lesen den Namen jeweils anders.)

## Was ihn unterscheidet

Die meisten OWL-Reasoner verlangen, dass man der Implementierung vertraut. Dali verlangt Vertrauen in den
Lean-Kernel, in die Formulierung der Sätze und in den Leser, der Ihre Datei übersetzt:

- **„Unerfüllbar“ / „Subsumtion gilt“** kommt mit einem vom Kernel geprüften Beweis, der in *jeder*
  Interpretation gilt, die die Wissensbasis erfüllt.
- **„Erfüllbar“ / „Subsumtion gilt nicht“** kommt mit einem endlichen Gegenmodell. Der Kernel prüft, dass
  es *jedes* Axiom der Wissensbasis erfüllt.

Der Reasoner selbst kann Fehler haben, aber eine falsche Antwort kann kein solches Zertifikat tragen.
Reicht das Budget nicht, antwortet er *unknown* und rät nicht. Terminierung und Vollständigkeit sind nicht
bewiesen, die Korrektheit von Beweisen und Gegenmodellen schon.

Nur der Kern von Lean: kein Mathlib, kein `sorry`, kein `native_decide`; `#print axioms` zeigt nur die
drei Standardaxiome.

## Schnellstart

Sie brauchen [elan](https://github.com/leanprover/elan) (es installiert die Lean-Version aus
`lean-toolchain`) und Python 3.10 oder neuer, sonst nichts.

```
git clone https://github.com/baojie/dali && cd dali
scripts/tour.py               # geführte Tour im Terminal (Englisch oder Chinesisch)
```

Der erste Lauf übersetzt den Reasoner und dauert einige Minuten. Die Tour und die Ausgaben der
Befehlszeile gibt es auf Englisch und Chinesisch, nicht auf Deutsch.

## Eigene Fragen stellen

Schreiben Sie eine Ontologie in Manchester-Syntax (Vorlagen: [`examples/tour/`](examples/tour)):

```
scripts/dali.py check    DATEI                          # konsistent?
scripts/dali.py classify DATEI                          # Klassenhierarchie, unerfüllbare Klassen
scripts/dali.py sat      DATEI "Bird and not Flyer"     # kann diese Klasse Mitglieder haben?
scripts/dali.py sub      DATEI Penguin Animal           # ist jeder Penguin ein Animal?
scripts/dali.py type     DATEI Carol "hasAncestor some Noble"   # ist Carol eines?
```

## Geschwindigkeit

Dieselben 14 ORE-2015-Ontologien (8 EL, 6 DL), dieselbe Maschine und Toolchain, das aus jedem
Release-Tag gebaute Programm, Benutzer-CPU in Sekunden, Limit 150 s je Ontologie. Jeder beendete Lauf
liefert in allen Versionen dieselbe Antwort.

| Version | 0.17 | 0.20 | 0.24 | 0.28 | 0.29 | 0.30 | 0.34 | 0.37 | 0.38 | 0.43 | 0.45 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Summe über 14 Ontologien (s) | 1908+ | 1274+ | 1040+ | 668 | 372 | 239 | 145 | 130 | 92 | 86 | 70 |
| In 150 s nicht beendet | 12 | 7 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

„+“ markiert eine untere Schranke: unbeendete Läufe zählen als 150 s. v0.45.0 ist mindestens 27-mal
schneller als v0.17.0 und 9,5-mal schneller als v0.28.0. Methode und alle Versionen:
[speed by version](docs/2026-12-26-version-speedup.md) (englisch).

Seit v0.62.0 kombiniert die Klassifikation EL-Zertifikate mit der Tableau-Suche.
Ein aus ausgewählten Axiomen erzeugtes Modell darf erst dann Kandidaten ausschließen,
wenn es die Prüfung gegen die gesamte TBox bestanden hat.

Seit v0.63.0 können zwei Existenzforderungen am selben Knoten für eine funktionale Rolle
denselben Nachfolger verwenden. Der Prüfer kontrolliert das Ergebnis anhand der gesamten TBox.

Seit v0.64.0 verbindet eine geprüfte Regel Existenz- und Allquantoren. Der Modellbauer
kann die Anforderungen an einen Nachfolger für jeden Ausgangsknoten getrennt behandeln.

Seit v0.64.1 wird beim Aktualisieren der Blockierung das Array der bisherigen Zustände nicht mehr für jeden Knoten kopiert.

Seit v0.65.0 gruppiert Dali bei Inklusionen der Form A ⊑ ∃r.B mit einer einzigen Rolle
die Namen nach den Ziffern ihrer Nummern. Ein geprüfter Graph trennt alle verschiedenen
Namen. Scheitert die Prüfung der gesamten Wissensbasis, läuft die bisherige Suche weiter.
Bei einem inversen Rollenpaar und atomaren Inklusionen verwendet eine zweite Konstruktion
zwei gemeinsame Zeugen und prüft die atomare Hierarchie mit einem EL-Zertifikat.

Seit v0.66.0 indiziert das Tableau Allquantoren in Labelreihenfolge und merkt sich erfüllte Verbindungen zu Nominalen. Beim Verschmelzen von Knoten werden beide Indizes neu aufgebaut.

Seit v0.67.0 können sich alle Individuen einer großen ABox ein Objekt teilen. Literale behalten eigene Knoten. Bei disjunkten Klassen kann die EL-Sättigung gemeinsame Vertreter je Typ liefern. Vor der Trennung der ABox wird das Modell an der gesamten Wissensbasis geprüft.

Seit v0.68.0 kann die hybride Klassifikation einen Graphen früh verwerfen, wenn zwei Ziele einer funktionalen Rolle darin verschieden bleiben. Ein weiterer Versuch lässt den Ausgangsknoten weg und prüft den Graphen an der gesamten Wissensbasis.

Seit v0.69.0 können Subjekte funktionaler Datenattribute getrennte Knoten behalten. Der Prüfer verwendet eine Wertetabelle für Literale und eine nachweislich äquivalente Hashmenge zur Prüfung auf doppelte Werte.

Seit v0.70.0 speichert das Tableau für jede Rolle und Kantenrichtung die transitiven Oberrollen. Bei der Verarbeitung von Allquantoren nutzt es diese Liste erneut. Der Prüfer kontrolliert jeden Schritt anhand der Rollenaxiome.

Seit v0.71.0 kann Dali bei der Klassifikation die erste und die letzte Alternative einer Disjunktion in getrennten Modellen ausprobieren. Nur geprüfte Modelle können Subsumtionen widerlegen. Offene Paare gehen an die Beweissuche.

Seit v0.71.1 endet die Sättigung vorzeitig, sobald die Gesamtzahl der eingereihten Fakten das Iterationsbudget erreicht. Bei ORE 9835 erreicht die Klassifikation mit 12 GiB die Tableau-Suche, überschreitet aber das Zeitlimit.

Seit v0.72.0 kann die Klassifikation auch bei inversen Rollen frühere aktive Knoten mit passenden Labels wiederverwenden. Verletzt der Graph eine Vorgängerbedingung, verwirft ihn der Prüfer. Offene Einzeltests werden mit Vorfahrenblockierung wiederholt.

Seit v0.73.0 führt jede lokale Tableauregel eine geordnete Menge ausstehender Knoten. Eine neue Kante kann eine zweigliedrige Kette am Nachbarknoten vervollständigen. Erzwungene Verschmelzungen ergänzen die Suchindizes. Der Prüfer bleibt unverändert.

Seit v0.74.0 unterstützt Dali owl:topDataProperty in der von OWL 2 DL zugelassenen Position. Jede Dateneigenschaft ist ihr untergeordnet. Das gilt auch bei Anfragen.

Seit v0.75.0 verarbeiten die Leser Schranken für owl:real und eine maskierte Tilde in Zeichenmustern. Rationale Grenzen teilen die irrationalen Zahlen für Prämissen und Anfragen in dieselben offenen Intervalle ein.

Seit v0.76.0 können Anfragen Datentypen aus Dokumenten mit anderen Präfixen oder lokalen RDF-Knoten verwenden. Bei der Klassifikation kann der Leser für funktionale Syntax isolierte Wertebereichsaxiome auslassen. Für tatsächlich verwendete Werte bleibt eine Definition des eigenen Datentyps erforderlich.

| Version | Klassifikation |
|---|---|
| 0.61 | Gruppengröße nach gemessenen Kosten |
| 0.62 | Hybride Klassifikation mit geprüften Modellen |
| 0.63 | Gemeinsame Nachfolger für funktionale Rollen |
| 0.64 | Allquantoren in Zertifikaten und Modellvorschlägen |
| 0.65 | Kompakte Modelle für Existenzquantoren |
| 0.66 | Inkrementelle Nachbarsuche |
| 0.67 | Ein Objekt oder gemeinsame Typvertreter |
| 0.68 | Früherkennung von Funktionskonflikten |
| 0.69 | Indizierte Prüfung von Literalen |
| 0.70 | Index für transitive Oberrollen |
| 0.71 | Geprüfte Modelle für Disjunktionen |
| 0.71.1 | Früher Abbruch bei erschöpftem Budget |
| 0.72 | Versuchsweise Teilmengenblockierung |
| 0.73 | Geordnete ausstehende Knoten |
| 0.74 | Oberste Dateneigenschaft |
| 0.75 | Reelle Grenzen und Muster |
| 0.76 | Dokumentübergreifende Datentypen |

Dali v0.70.0 löste **298/298 EL**- und **194/306 Pure DL**-Klassifikationsaufgaben.
Alle geprüften Antworten stimmten mit der Referenz überein. Die übrigen Zeilen
zeigen die veröffentlichten Ergebnisse der ORE 2015.

| Reasoner | EL (298) | Pure DL (306) |
|---|---:|---:|
| **Dali v0.70.0** | **298** | **194** |
| ELK | 298 | — |
| Konclude | 294 | 288 |
| MORe | 294 | 247 |
| HermiT | 272 | 236 |
| FaCT++ | 244 | 200 |
| Pellet | 261 | 187 |

Das Zeitlimit betrug jeweils 180 s pro Ontologie. Dali hatte 12 GiB Speicher,
die Umwandlung in JSON zählte nicht zur Laufzeit. Im Wettbewerb galt ein Speicherlimit von 10 GB.
Die Zeit zum Einlesen zählte zur Laufzeit. Die separaten Werte 287/257
für HermiT stammen vom Vergleich mit Dali v0.47.0 auf demselben Rechner
am 26. Dezember 2026 mit 10 GB. [Protokoll und Ergebnisse](docs/2026-12-25-performance-comparison.md).

Die vollständigen Testergebnisse, die Dateiübersicht, die Ausdrucksstärke je Version und die Roadmap
stehen im [englischen README](README.md).

## Autor und Lizenz

Dali Reasoner wird von [Jie Bao](https://github.com/baojie) mit Coding-Agenten entwickelt.
Lizenz: [Apache License 2.0](LICENSE).
