# Trzy wyniki w prostych przykładach — przewodnik do niezależnej recenzji

Konrad Spyrka, 17 grudnia 2026. Prace opracowywane z dużą pomocą AI. Dowody dotyczą konkretnych modeli matematycznych; nie zostały niezależnie zrecenzowane. Nie przedstawiam ich jako rozwiązania genezy uniwersaliów semantycznych.

## 1. Znajomość znaczenia a jego nauczenie się

Wyobraź sobie pięć kółek. Nowe słowo oznacza „co najwyżej dwa” albo „od dwóch do trzech” niebieskich kółek. W treningu nie widać liczby kółek, tylko dwie wskazówki i prawdziwość zdania.

| | Kanał A | Kanał B |
|---|---:|---:|
| Przewidywanie prawdy, jeśli znasz znaczenie | 75% | 75% |
| Rozpoznanie, które z dwóch znaczeń jest ukryte, po 1 przykładzie | 50% | 62,5% |
| Rozróżnialne klasy wszystkich 16 tablic prawdy | 11 | 16 |

Dlaczego? W A dwa docelowe znaczenia generują identyczny rozkład danych, w B nie. W A żaden algorytm nie może zwiększyć średniej trafności rozróżnienia ponad 50% bez dodatkowych informacji. To nie jest twierdzenie o tym, że każdy uczestnik z osobna osiągnie 50%. [Dowód z pełną tabelą oraz twierdzenie ogólne](01_IDENTIFICATION.md).

## 2. Taka sama ekspozycja, inna transmisja

| Grupa | Połowa uczących się widzi | Druga połowa widzi |
|---|---|---|
| A | AB | CD |
| B | AC | BD |

Każda forma ma ekspozycję 50%, obie grupy widzą po dwie formy. Jednak w A związek między A i B ma szansę zostać przeniesiony, w B te formy nigdy nie są obserwowane razem. W prostym modelu z losowym odtwarzaniem niewidzianych form współczynnik transmisji iloczynu AB wynosi 1/2 wobec 0. Po t pokoleniach odpowiednio 2^(-t) wobec 0 (bez szumu i przy początkowym iloczynie +1). [Dowód i ostre granice ogólne](02_TRANSMISSION.md).

## 3. Koszt drugiego pytania zmienia architekturę słownika

Cztery ukryte sceny, trzy publiczne progi decyzji, dwa pytania tak/nie. Jeśli drugie pytanie jest tanie, warto zakodować wszystkie cztery sceny. Jeśli jest drogie, wygrywają proste pytania progowe. W dokładnym przykładzie optymalna strata to min(gamma/3,1/72), gdzie gamma jest ceną dodatkowego pytania. Przejście następuje przy gamma=1/24. To model decyzji, nie dowód pochodzenia monotoniczności w językach. Osobny model z budżetem żalu ma nieciągłą granicę informacyjną, która znika po zniesieniu ograniczenia jednego stałego słownika. [Dowody, tabela wszystkich 29 słowników i reprodukcja](03_DICTIONARY.md).

## Co konkretnie prosimy recenzenta ocenić?

Każdy z trzech tekstów jest samodzielny w zakresie głównego dowodu i ma własne pytanie o możliwy wcześniejszy odpowiednik. Nie prosimy o ogólną akceptację teorii ani potwierdzenie „przełomu”. Najpierw należy wskazać błąd, równoważne wcześniejsze twierdzenie albo ograniczenie zastosowania.

Stan techniczny: [certyfikat 476+8 deklaracji Lean](../rc193/FINAL_CERTIFICATE.md); [RC198, wszystkie workflow pozytywne](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/50133523442), [testy obliczeniowe i HTTP](https://github.com/Fonterwastaken/language-evolution-research/actions/runs/50133523906). Certyfikat nie obejmuje automatycznie całej narracji analitycznej. Testy eksperymentu są syntetyczne. Pierwszeństwo naukowe, recenzja zewnętrzna i walidacja na uczestnikach pozostają otwarte. Angielskie noty przeznaczone są dla recenzentów międzynarodowych; ten przewodnik jest w języku polskim.
