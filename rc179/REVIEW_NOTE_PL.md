# Po uwagach prof. Szymanika — przykład i rozgraniczenie tez

Dziękuję za krytykę. Najważniejsza korekta: optymalny próg w zadaniu decyzyjnym nie jest jeszcze wyjaśnieniem monotoniczności kwantyfikatorów.

**Co modeluję?** Trzech studentów stanowi zbiór A, a B to osoby, które zdały. Losuję jednego studenta i otrzymuję punkt, jeśli zdał. Cztery możliwe wyniki to 0, 1/3, 2/3, 1. Mogę zdecydować, czy przy danym koszcie wziąć udział. Mam dwa zapisane pytania tak/nie, pierwsze sprawdzenie jest darmowe, drugie kosztuje gamma. Każda liczebność i każda z trzech cen pośrodku sąsiednich wyników jest równie prawdopodobna.

Dwa progi rozróżniają trzy grupy. Dwa bity kodu rozróżniają wszystkie cztery liczebności, ale część decyzji wymaga drugiego pytania. Dokładna minimalna strata to min(gamma/3,1/72), z przejściem przy gamma=1/24. Przy większym budżecie n-1 można zapisać wszystkie progi; przy n=6 i m=2 efekt nadal istnieje, mimo że cztery kody nie wystarczą do rozróżnienia sześciu scen. Ogólny zakres to 2<=m<=n-2. Poprzedni opis pełnego rozróżnienia przy tanim odczycie był za mocny.

![Cztery sceny i koszt odczytu](four_scenes.svg)

**Dlaczego to nie wystarcza do wyjaśnienia języka?** Wynik rośnie z liczbą zdających właśnie dlatego, że tak zdefiniowałem fizyczne zadanie. Zmiana nagrody na „dokładnie jeden zdał” prowadzi do niemonotoniczności. Konserwatywność i niezależność od tożsamości studentów wynikają w tym przykładzie z konstrukcji zadania. Nie wynika z nich automatycznie literalne znaczenie.

**Alternatywna hipoteza do zbadania.** Bez zadania progowego dopuściłem wszystkie sześć reguł prawdziwych dla dwóch spośród czterech liczebności. Zmieniłem wyłącznie to, które liczebności bywają mylone, zachowując ich częstości i prawdopodobieństwo poprawnego odczytu. Dokładny mały model iterowanego uczenia MAP po czterech przykładach daje około 72% reguł monotonicznych dla naturalnego sąsiedztwa i 7,9% dla zmienionego. Przy posterior sampling wspólny prior pozostaje stacjonarny; bez kontroli częstości prawdy model MAP faworyzuje także reguły stałe. To warunkowy wynik, nie dowód pochodzenia uniwersaliów. Wskazane prace Carcassiego i współautorów oraz Chemli i współautorów są kluczowymi precedensami, a naturalność mechanizmu wymaga testu.

Proponuję osobny eksperyment nabywania znaczenia, z nieujawnionymi regułami i testem prawdziwości nowych, w pełni widocznych scen (w tym zmiana osób i elementów poza A). Najbardziej zależy mi na krytyce założeń i tego, czy taki kontrast ma sens językoznawczy. Projekt rozwijany ze znaczną pomocą AI; nie ma niezależnej recenzji nowych wyników ani badań z uczestnikami.

Dodatkowo sprawdziłem model, w którym pomyłki wynikają z błędnego odczytania statusu poszczególnych studentów, a nie z odgórnie zadanej ścieżki liczebności. [Dokładne wyniki](../rc180/NATURAL_NOISE.md) pokazują podobny kierunek efektu w dwóch takich modelach. Nie oznacza to jeszcze, że ludzie faktycznie popełniają takie błędy.
