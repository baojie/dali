// Classify an ontology with another reasoner, for comparison (scripts/ore.py).
// Usage: java -cp robot.jar:CLASSES Reference hermit|elk FILE
// Prints "inconsistent", or one line "unsat<TAB>C" per unsatisfiable class and one line
// "sub<TAB>C<TAB>D" per pair of satisfiable named classes C ≠ D with C ⊑ D (indirect ones
// included), D not owl:Thing. Imports are not followed.
import java.io.BufferedWriter;
import java.io.File;
import java.io.OutputStreamWriter;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.io.FileDocumentSource;
import org.semanticweb.owlapi.model.MissingImportHandlingStrategy;
import org.semanticweb.owlapi.model.OWLClass;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyLoaderConfiguration;
import org.semanticweb.owlapi.model.OWLOntologyManager;
import org.semanticweb.owlapi.reasoner.InferenceType;
import org.semanticweb.owlapi.reasoner.OWLReasoner;
import org.semanticweb.owlapi.reasoner.OWLReasonerFactory;
import org.semanticweb.owlapi.model.parameters.Imports;

public class Reference {
    public static void main(String[] args) throws Exception {
        OWLOntologyLoaderConfiguration config = new OWLOntologyLoaderConfiguration()
            .setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT)
            .setStrict(false);
        OWLOntologyManager manager = OWLManager.createOWLOntologyManager();
        OWLOntology ont = manager.loadOntologyFromOntologyDocument(new FileDocumentSource(new File(args[1])), config);
        OWLReasonerFactory factory = args[0].equals("elk")
            ? new org.semanticweb.elk.owlapi.ElkReasonerFactory()
            : new org.semanticweb.HermiT.ReasonerFactory();
        OWLReasoner reasoner = factory.createReasoner(ont);
        BufferedWriter out = new BufferedWriter(new OutputStreamWriter(System.out, "UTF-8"));
        if (!reasoner.isConsistent()) {
            out.write("inconsistent\n");
            out.close();
            return;
        }
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);
        for (OWLClass c : reasoner.getUnsatisfiableClasses().getEntitiesMinusBottom())
            out.write("unsat\t" + c.getIRI() + "\n");
        for (OWLClass c : ont.getClassesInSignature(Imports.EXCLUDED)) {
            if (c.isOWLThing() || c.isOWLNothing() || !reasoner.isSatisfiable(c)) continue;
            java.util.Set<OWLClass> sups = new java.util.HashSet<>(reasoner.getSuperClasses(c, false).getFlattened());
            sups.addAll(reasoner.getEquivalentClasses(c).getEntities());
            for (OWLClass d : sups) {
                if (d.isOWLThing() || d.equals(c)) continue;
                out.write("sub\t" + c.getIRI() + "\t" + d.getIRI() + "\n");
            }
        }
        out.close();
    }
}
