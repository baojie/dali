// Write OWL documents in the other OWL 2 syntaxes with the OWL API (from data/tools/robot.jar).
// Usage: java -cp robot.jar:. Convert LIST, where each line of LIST is FILE<TAB>BASE-IRI.
// For FILE.owl it writes FILE.ttl, FILE.owx, FILE.omn and FILE.ofn next to it, or FILE.error with the reason. Imports are not followed.
import java.io.FileOutputStream;
import java.io.PrintWriter;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.formats.FunctionalSyntaxDocumentFormat;
import org.semanticweb.owlapi.formats.ManchesterSyntaxDocumentFormat;
import org.semanticweb.owlapi.formats.OWLXMLDocumentFormat;
import org.semanticweb.owlapi.formats.PrefixDocumentFormat;
import org.semanticweb.owlapi.formats.TurtleDocumentFormat;
import java.io.FileInputStream;
import java.nio.file.Files;
import java.nio.file.Paths;
import org.semanticweb.owlapi.io.StreamDocumentSource;
import org.semanticweb.owlapi.model.IRI;
import org.semanticweb.owlapi.model.MissingImportHandlingStrategy;
import org.semanticweb.owlapi.model.OWLDocumentFormat;
import org.semanticweb.owlapi.model.OWLOntology;
import org.semanticweb.owlapi.model.OWLOntologyLoaderConfiguration;
import org.semanticweb.owlapi.model.OWLOntologyManager;

public class Convert {
    public static void main(String[] args) throws Exception {
        OWLOntologyLoaderConfiguration config = new OWLOntologyLoaderConfiguration()
            .setMissingImportHandlingStrategy(MissingImportHandlingStrategy.SILENT)
            .setStrict(false);
        for (String line : Files.readAllLines(Paths.get(args[0]))) {
            String name = line.split("\t")[0], base = line.split("\t")[1];
            String stem = name.replaceAll("\\.[^./]+$", "");
            OWLOntologyManager m = OWLManager.createOWLOntologyManager();
            try {
                OWLOntology o = m.loadOntologyFromOntologyDocument(new StreamDocumentSource(new FileInputStream(name), IRI.create(base)), config);
                OWLDocumentFormat[] formats = {new TurtleDocumentFormat(), new OWLXMLDocumentFormat(),
                    new ManchesterSyntaxDocumentFormat(), new FunctionalSyntaxDocumentFormat()};
                String[] exts = {"ttl", "owx", "omn", "ofn"};
                OWLDocumentFormat source = m.getOntologyFormat(o);
                for (int i = 0; i < formats.length; i++) {
                    if (source instanceof PrefixDocumentFormat && formats[i] instanceof PrefixDocumentFormat) {
                        ((PrefixDocumentFormat) formats[i]).copyPrefixesFrom((PrefixDocumentFormat) source);
                    }
                    try (FileOutputStream out = new FileOutputStream(stem + "." + exts[i])) {
                        m.saveOntology(o, formats[i], out);
                    }
                }
            } catch (Throwable e) {
                try (PrintWriter w = new PrintWriter(stem + ".error")) {
                    w.println(e.toString().split("\n")[0]);
                }
            }
        }
    }
}
