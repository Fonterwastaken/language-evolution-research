# Jak struktura obserwacji może wpływać na dobór znaczeń kwantyfikatorów

Konrad Spyrka — krótka nota do dyskusji, 16 grudnia 2026 r.

**Co modeluję?** Trzech studentów stanowi zbiór A, a B to osoby, które zdały. Liczba zdających wynosi 0, 1, 2 lub 3. Porównuję dowolne binarne warunki prawdy, także niemonotoniczne, stałe, zależne od konkretnej osoby lub od osób spoza A. Uczący się otrzymuje niepełną informację o scenie.

**Korekta poprzedniego modelu.** W zadaniu decyzyjnym monotoniczność wynikała w dużej mierze z uporządkowania wyniku fizycznego. Zachowuję twierdzenie o koszcie dodatkowego odczytu jako wynik matematyczny, nie wyjaśnienie uniwersaliów. Zmiana architektury zachodzi dla 2 ≤ m ≤ n−2, nie wyłącznie m=n−2; przy m=n−1 wszystkie progi wystarczą. [Czteroscenowy przykład kosztowy](../rc179/four_scenes.svg).

**Nowa hipoteza.** Reguła powinna przekazywać informację o scenie, nie tylko być łatwa do odtworzenia. Mierzę poprawę przewidywania prawdziwości wypowiedzi względem przewidywania opartego jedynie na częstości prawdy. Przy czterech jednakowo częstych liczebnościach i lokalnym szumie obserwacji, bez funkcji użyteczności zależnej od liczby zdających, optimum jest regułą większościową lub jej negacją. Przykład:

![Cztery liczebności i porównanie czterech reguł](four_counts.svg)

W tym modelu dowód działa dla dowolnej skończonej liczby równomiernie rozłożonych liczebności i wszystkich predykatów binarnych. Stałe reguły przekazują zero informacji. Ilościowość i konserwatywność zależą od tego, jakie szczegóły sceny są dostępne, a nie od zakazu stosowania innych predykatów.

**Kontrprzykład i granice.** Jeśli każdy status studenta jest przekłamany niezależnie z prawdopodobieństwem 25%, a część obserwacji pokazuje również tożsamości, dokładne obliczenie wszystkich 256 funkcji daje przejście od większości do reguły o konkretnej osobie przy udziale 83/128 obserwacji indywidualnych. Po dodaniu osoby spoza A (65 536 funkcji) w tym modelu konserwatywność utrzymuje się dłużej niż ilościowość. Ogólniej, nawet identyczne częstości scen i prawdopodobieństwa poprawnego odczytu nie gwarantują żadnej z tych właściwości: można skonstruować kanał faworyzujący dowolny zrównoważony podział.

**Co jeszcze trzeba sprawdzić?** Naturalność lokalnego szumu, ograniczenie informacji o tożsamości i elementach spoza A, stabilność między rozmiarami restryktora oraz to, czy presja na informatywność rzeczywiście wpływa na wybór znaczeń. Nie utożsamiam tego z dowodem historycznej genezy kwantyfikatorów. Prace Carcassiego, Steinert-Threlkelda i Szymanika oraz Chemli, Buccoli i Dautriche są ważnymi precedensami. Projekt rozwijam z dużą pomocą AI. Nie mam niezależnej recenzji nowych twierdzeń ani danych od uczestników.

[Dowody i założenia](../rc181/THEOREMS.md) · [Test spoza restryktora](../rc182/OUTSIDE_RESTRICTOR.md) · [Twierdzenie o ograniczeniach](../rc183/NO_GO.md) · [Projekt testu empirycznego](../rc181/FALSIFICATION_PROTOCOL.md)


**Istotne nowe ograniczenie:** w bardziej naturalnym kanale niezależnych błędów poszczególnych statusów, przy obserwacji tylko liczby zdających, można udowodnić optymalność zrównoważonych progów dla dostatecznie dużego szumu. Jednak dla parzystej liczby studentów i małego szumu istnieją reguły niemonotoniczne lepsze od każdego progu. Dla dwóch studentów przejście jest dokładne: przy kwadracie korelacji kanału poniżej 2/3 optymalne są progi, powyżej — parzystość. [Dowód i dokładne testy](../rc185/BINOMIAL_CHANNEL.md). Nie należy więc utożsamiać lokalnego szumu na równomiernych liczebnościach z dowolnym naturalnym kanałem obserwacji.
