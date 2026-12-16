# Krótka odpowiedź merytoryczna po krytyce — RC181

**Co zmieniłem.** Nie próbuję już wyprowadzać uniwersaliów z zadania progowego. W poprzednim modelu rosnący wynik fizyczny w dużej mierze tłumaczył samą monotoniczność. Wynik o koszcie odczytu pozostaje twierdzeniem o architekturze decyzji, dla 2<=m<=n-2, nie ogólną teorią kwantyfikatorów.

**Przykład.** Trzech studentów, od 0 do 3 zdających; wszystkie funkcje prawdy dopuszczalne, także stałe i zależne od konkretnej osoby. Przyjmijmy, że obserwator otrzymuje zaszumioną liczebność, nie tożsamości, a pomyłki są lokalne. Mierzę, o ile dana reguła pomaga przewidywać prawdziwość wypowiedzi względem samej częstości prawdy (redukcja błędu kwadratowego lub logarytmicznego). Reguła stała daje zero zysku, a zrównoważony próg maksymalizuje oba kryteria. Dowód działa dla dowolnej skończonej liczby równomiernie rozłożonych liczebności. Wyjaśnienie ilościowości i konserwatywności zależy od rzeczywiście dostępnej informacji o tożsamości i elementach poza restryktorem, a nie od wykluczenia takich reguł z przestrzeni kandydatów.

**Próba obalenia.** Gdy zachowamy trzy niezależne statusy zdania i symetryczne błędy odczytu każdego z nich (25%), lecz część obserwacji ujawnia także tożsamość, dokładna enumeracja wszystkich 256 funkcji daje zmianę optimum. Do udziału takich obserwacji 83/128 wygrywa większość albo jej negacja, powyżej wygrywa reguła o jednym konkretnym studencie. Przy równości obie architektury są optymalne. Dla czterech studentów występuje także pośrednia faza. Zatem nie wystarcza sama wymienność studentów: potrzebny jest empirycznie uzasadniony mechanizm obserwacji. Dla dowolnej liczby osób przy pełnej indywidualnej obserwacji z niezależnym szumem optimum kwadratowego zysku informacyjnego jest pojedynczą współrzędną. To przeczy bezwarunkowej interpretacji.

**Co to mówi o języku?** Jest to warunkowy mechanizm selekcji informacyjnej, nie dowód historycznej genezy uniwersaliów. Zmiana struktury dostępnych wskazówek może zmieniać przewagę monotonicznych i ilościowych reguł. Rzeczywiste znaczenie, naturalność kanału, wspólna orientacja między rozmiarami restryktora i presja selekcji wymagają oddzielnych testów. Nie twierdzę, że wynik jest bezpośrednio nowy względem literatury o spójności, uczeniu i efektywnej komunikacji.

[Dłuższy dowód i kontrprzykłady](THEOREMS.md), [wyniki reprodukcji](results.json). Projekt rozwijany ze znaczną pomocą AI; nowe twierdzenia nie są objęte wcześniejszym certyfikatem Lean.


Dodatkowa kontrola: do trzech studentów dodałem osobę spoza tej grupy i dopuściłem wszystkie 65 536 funkcji na czterech statusach. W tym dokładnym modelu konserwatywność utrzymuje się aż do pełnej obserwacji indywidualnej, podczas gdy ilościowość zanika wcześniej, przy udziale 83/128. Są to więc rzeczywiście dwie odrębne właściwości, nie jeden wspólny efekt. [Dowód obliczeniowy i ograniczenia](../rc182/OUTSIDE_RESTRICTOR.md).

[Jednostronicowa wersja do konsultacji](../rc183/ONE_PAGE_PL.md) zawiera nowy rysunek i wszystkie najważniejsze ograniczenia bez wewnętrznych oznaczeń w treści.
