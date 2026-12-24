import java.util.*;
import java.util.stream.*;

/** Conteggio diretto: scorre uno per uno tutti gli alberi binari con n nodi e, per ogni motivo, prova la definizione
 *  dell'articolo (arXiv:2306.08420, sezione 2.2). Non usa nessuna formula e nessuna semplificazione del motivo.
 *
 *  Gli alberi. Ogni albero e' una parola di parentesi "1 S 0 D": 1 apre un nodo, segue il sottoalbero sinistro S, 0 lo
 *  chiude, segue il sottoalbero destro D. Le parole bilanciate con n uni sono tutti gli alberi, una volta ciascuno.
 *
 *  Il motivo. sta(p, v) dice se il pezzo di motivo che parte da p si puo' mettere nell'albero con p su v:
 *      arco stretto verso il figlio q: q deve stare proprio sul figlio di v dallo stesso lato;
 *      arco largo: q deve stare su uno qualunque dei nodi del sottoalbero di v da quel lato.
 *  I pezzi di sinistra e di destra finiscono in sottoalberi separati, quindi due nodi del motivo non cadono mai sullo
 *  stesso nodo: la funzione f dell'articolo e' iniettiva da se'.
 *
 *  Uso: java ContaAlberi.java n motivo [motivo ...]     stampa alberi, quanti evitano ciascun motivo, millisecondi */
public class ContaAlberi {
    static final int PREFISSO = 14;

    static class Motivo {
        final int[] sx = new int[32], dx = new int[32];
        final boolean[] stretto = new boolean[32];
        final String testo;
        int nodi = 0, pos = 0;

        Motivo(String t) {
            testo = t;
            nodo(true);
            if (pos != t.length()) throw new IllegalArgumentException("resta del testo in " + t);
        }

        int nodo(boolean s) {
            int i = nodi++;
            stretto[i] = s;
            sx[i] = pezzo();
            dx[i] = pezzo();
            return i;
        }

        int pezzo() {
            char c = testo.charAt(pos++);
            if (c == '0') return -1;
            if (c != '(' && c != '[') throw new IllegalArgumentException("carattere inatteso in " + testo);
            int i = nodo(c == '(');
            if (testo.charAt(pos++) != (c == '(' ? ')' : ']')) throw new IllegalArgumentException("parentesi in " + testo);
            return i;
        }
    }

    final int n;
    final Motivo[] motivi;
    final int[] sx, dx, aperti;
    final long[] conti;                        // conti[0] = alberi scorsi, poi quanti evitano ciascun motivo
    int nodi = 0, cima = 0, ultimo = -1;       // ultimo = nodo aperto o chiuso per ultimo
    boolean appenaAperto = false;

    ContaAlberi(int n, Motivo[] motivi) {
        this.n = n;
        this.motivi = motivi;
        sx = new int[n];
        dx = new int[n];
        aperti = new int[n];
        Arrays.fill(sx, -1);
        Arrays.fill(dx, -1);
        conti = new long[motivi.length + 1];
    }

    boolean sta(Motivo m, int p, int v) {
        return lato(m, m.sx[p], sx[v]) && lato(m, m.dx[p], dx[v]);
    }

    /** q = figlio nel motivo (-1 se non c'e'), w = figlio nell'albero dallo stesso lato (-1 se non c'e'). */
    boolean lato(Motivo m, int q, int w) {
        if (q < 0) return true;
        if (w < 0) return false;
        return sta(m, q, w) || !m.stretto[q] && (lato(m, q, sx[w]) || lato(m, q, dx[w]));    // arco largo: anche piu' sotto
    }

    void prova() {
        conti[0]++;
        for (int j = 0; j < motivi.length; j++) {
            boolean contiene = false;
            for (int v = 0; v < n && !contiene; v++) contiene = sta(motivi[j], 0, v);
            if (!contiene) conti[j + 1]++;
        }
    }

    /** Continua la parola in tutti i modi possibili. Se prefissi non e' null si ferma dopo PREFISSO simboli e li mette li'. */
    void continua(char[] parola, int lunga, List<String> prefissi) {
        if (prefissi != null && (lunga == PREFISSO || nodi == n)) { prefissi.add(new String(parola, 0, lunga)); return; }
        if (nodi == n) { prova(); return; }       // mancano solo le chiusure: l'albero e' completo
        boolean eraAperto = appenaAperto;
        int era = ultimo;
        // simbolo 1: un nodo nuovo, figlio sinistro di quello appena aperto o figlio destro di quello appena chiuso
        apri();
        parola[lunga] = '1';
        continua(parola, lunga + 1, prefissi);
        nodi--;
        cima--;
        if (era >= 0) { if (eraAperto) sx[era] = -1; else dx[era] = -1; }
        // simbolo 0: chiude il sottoalbero sinistro dell'ultimo nodo ancora aperto
        if (cima > 0) {
            chiudi();
            parola[lunga] = '0';
            continua(parola, lunga + 1, prefissi);
            aperti[cima++] = ultimo;
        }
        ultimo = era;
        appenaAperto = eraAperto;
    }

    void apri() {
        int v = nodi++;
        if (ultimo >= 0) { if (appenaAperto) sx[ultimo] = v; else dx[ultimo] = v; }
        aperti[cima++] = v;
        ultimo = v;
        appenaAperto = true;
    }

    void chiudi() {
        ultimo = aperti[--cima];
        appenaAperto = false;
    }

    public static void main(String[] a) {
        long inizio = System.nanoTime();
        int n = Integer.parseInt(a[0]);
        Motivo[] motivi = Arrays.stream(a).skip(1).map(Motivo::new).toArray(Motivo[]::new);
        List<String> prefissi = new ArrayList<>();
        new ContaAlberi(n, motivi).continua(new char[2 * n], 0, prefissi);
        long[] tot = prefissi.parallelStream().map(s -> {
            ContaAlberi c = new ContaAlberi(n, motivi);
            for (char x : s.toCharArray()) if (x == '1') c.apri(); else c.chiudi();
            c.continua(new char[2 * n], 0, null);
            return c.conti;
        }).reduce(new long[motivi.length + 1], (u, v) -> IntStream.range(0, u.length).mapToLong(i -> u[i] + v[i]).toArray());
        StringBuilder s = new StringBuilder();
        for (long t : tot) s.append(t).append(' ');
        System.out.println(s.append((System.nanoTime() - inizio) / 1_000_000));
    }
}
