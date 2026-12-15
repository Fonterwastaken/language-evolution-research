# Nota do dyskusji językoznawczej — znaczenie, prawda i strategia działania

Konrad Spyrka, 16 grudnia 2026. Niezależny projekt uczniowski, intensywnie wspomagany przez AI. Proszę o krytykę założeń, przykładów i testów; nie o zatwierdzenie ogólnej teorii języka. Wszystkie przykłady są skonstruowane, nie są wynikami badania uczestników.

## 1. Co dokładnie modelujemy?

Uczący się rozważa konkurencyjne warunki prawdziwości nowego wyrażenia. Nie widzi wszystkich własności sceny. Może poznać część informacji, regułę działania lub ich kombinację. Pytanie: kiedy te dane pozwalają odróżnić dwa znaczenia, a kiedy tylko wyuczyć poprawną strategię w danym zadaniu? Matematyka dotyczy identyfikowalności w jawnie określonym eksperymencie, nie pełnego znaczenia słowa.

Przykład: przy trzech studentach i dwóch zdających, „co najmniej dwóch spośród trzech studentów zdało” i „dokładnie dwóch spośród trzech studentów zdało” są prawdziwe. Przy trzech zdających tylko pierwsze jest prawdziwe. W tym samym kontekście „dokładnie dwóch zdało” pociąga „co najmniej dwóch zdało”. Nie jest to symetryczne rozróżnienie. Nowy wynik matematyczny RC103 mówi, że dla takich zagnieżdżonych warunków prawdy i jawnych etykiet prawda/fałsz, zmiana samej obserwowalności sceny nie zmienia jednopróbkowej odległości TV. Równa częstość prawdy oraz wynikanie wymuszają równość znaczeń na rozważanym zbiorze scen. Przy przykładach wyłącznie pozytywnych sytuacja jest inna. Nie wolno więc bezpośrednio uogólniać symetrycznego eksperymentu Paper 01 na każde wynikanie.

## 2. Konkretny eksperyment rozdzielający znaczenie od działania

W ograniczonym świecie z czterema scenami liczba pozytywnych obiektów w grupie trzech wynosi k=0,1,2,3; każda wartość k jest równie prawdopodobna (to konstrukcja, nie częstość z języka). Hipotezy o nowym słowie to b1: k=1 lub 2, b2: k jest nieparzyste. Oba mają tę samą częstość prawdy, lecz nie pozostają w relacji wynikania. W modelu istnieją dwie optymalne polityki o identycznym koszcie i dopasowanym eksperymencie znanego znaczenia, ale odmiennym wyniku identyfikacji (7/12 vs 2/3). To nie jest twierdzenie o tym, że polskie „nieparzysty” i „co najmniej jeden, najwyżej dwa” są psychologicznie równie trudne. W eksperymencie używamy neutralnych nowych etykiet i sprawdzamy rozumienie, czas, pamięć, znajomość etykiet.

Oddzielnie manipulujemy trzema zmiennymi: (i) językowy zakres rzeczownika A, (ii) fizyczny zbiór elementów, które wpływają na powodzenie urządzenia, (iii) cena działania. Na przykład w grupie trzech studentów zdało dwóch; poza grupą jest dodatkowy zdający pracownik. Prawdziwość zdania „co najmniej dwóch studentów zdało” się nie zmienia, gdy pracownik zdaje albo nie zdaje, lecz wynik urządzenia reagującego na wszystkich zdających może się zmienić. Następnie zamieniamy, kto jest studentem przy stałym fizycznym wyniku, lub zmieniamy koszt bez zmiany prawdy. Pytamy osobno: „Czy zdanie jest prawdziwe?”, „Czy należy uruchomić urządzenie?”, „Jak naturalna jest wypowiedź?”; próbę transferu wykonujemy bez premii za uruchomienie. Jeśli uczestnik zmienia tylko decyzję przy zmianie ceny, nie jest to dowód zmiany znaczenia. Jeśli zmienia ocenę prawdy, potrzebujemy alternatyw: pragmatyczna akomodacja, zmiana interpretacji domeny, błąd zrozumienia, polisemiczność, uczenie strategii. Neutralne etykiety, kontrbalansowanie i oddzielny pomiar pewności są konieczne.

## 3. Testy sprzecznościowe i komponenty

„Piotr jest kawalerem, ale ma żonę” — sprzeczność przy zwykłym sensie, tej samej osobie i czasie; „Piotr jest kawalerem, ale mieszka z rodzicami” nie jest sprzeczne. Porównujemy hipotetyczne reguły „dorosły nieżonaty mężczyzna” i „dorosły nieżonaty mężczyzna mieszkający sam”. Trening obejmujący wyłącznie mieszkających samotnie nie rozdziela hipotez. Dodajemy niezależnie stan cywilny i miejsce zamieszkania. Nie jest to kompletna definicja leksemu, ani automatyczny test wszystkich znaczeń. „Co najmniej dwóch zdało, ale zdało trzech” nie jest literalnie sprzeczne, choć może być pragmatycznie nienaturalne. Rozróżniamy sprzeczność, implikaturę, presupozycję i zmianę kontekstu.

„Jan wie, że p” vs „Jan sądzi, że p” — klasyczny kontrast faktywności; negacja, pytania i zasięg wymagają osobnego materiału. Nie traktujemy niewiedzy jako negacji p. Model Kripkego z refleksywną relacją wiedzy ilustruje wynik logiczny, nie opisuje automatycznie faktywności wszystkich wypowiedzi w polszczyźnie. Można wykorzystać oceny wynikanie/sprzeczność/neutralność, osobno akceptowalność i pewność. W rekonstrukcji historycznej wystąpienie w kontekście nie jest etykietą prawdziwości, a brak wystąpienia nie dowodzi fałszu. Przed zastosowaniem modelu potrzeba jawnej hipotezy o procesie powstawania i zachowania świadectw.

## 4. Dotychczasowe dane

Reanaliza LingFeatured NLI (Ziembicki, Seweryn i Wróblewska, doi:10.1017/S1351324923000220) objęła 2432 par. W ponownym treningu po usunięciu największego komponentu korekta decyzji względem częstości klas poprawiała średnie macro-F1 o 5,91 p.p. względem modelu niezależnych wskazówek; nie jest to zwycięstwo nad wszystkimi modelami ani dowód uczenia znaczenia. Po usunięciu adnotacji faktywności i głównej klasy semantycznej średnie macro-F1 spadło do 39,78%. Adnotacje ekspertów są częścią informacji wejściowej, a ich dostępność/niezależność trzeba rozpatrywać jawnie. To diagnostyka benchmarku, nie nowa niezależna ocena językowa. Repozytorium: https://github.com/Fonterwastaken/language-evolution-research.

## 5. Pytania do oceny

1. Czy przykłady rozdzielające literalną prawdę od celu działania rzeczywiście utrzymują ten sam sens wyrażenia, czy uczestnicy mogą dokonać akomodacji domeny? Jakie inne polskie kontrasty byłyby lepsze?
2. Jak kontrolować presupozycje, wieloznaczność, implikatury i negację, aby test sprzeczności nie był jedynie oceną naturalności?
3. Czy w korpusie NLI adnotacje faktywności/klasy semantycznej mogą wprowadzać częściową zależność od etykiety docelowej? Czy istnieje niezależny materiał do oceny bez tych adnotacji?
4. W jakim ograniczonym fragmencie diachronii da się jawnie modelować proces obserwacji i brak danych, bez utożsamiania go z treningiem z etykietami?

Nie zakładamy, że optymalna polityka działania jest znaczeniem. Nie ma jeszcze niezależnej recenzji, badań uczestników ani potwierdzenia pochodzenia uniwersaliów.

## Uzupełnienie RC104 — jednorazowe i wielokrotne rozpoznawanie

Jednopróbkowa niezmienność przy wynikaniu nie oznacza niezmienności uczenia. W czterech równoprawdopodobnych scenach, przy dwóch zagnieżdżonych warunkach prawdy o częstościach 1/4 i 3/4, zarówno pełny widok sceny, jak i brak widoku dają błąd 1/4 po jednej próbie. Po dwóch niezależnych próbach błędy idealnego obserwatora wynoszą odpowiednio 1/8 i 1/4. Przy pełnym widoku błąd spada do 2^(−n−1); przy samych etykietach opisuje go test dwóch rozkładów dwumianowych. To przykład teoretyczny, nie wynik eksperymentu na ludziach. Patrz [dowód RC104](../rc104/RESEARCH_RC104.md) §A. Dlatego w pilotażu należy mierzyć krzywe uczenia, nie tylko jedną trafność.
