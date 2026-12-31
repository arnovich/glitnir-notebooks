import SAIF.Profiles
import SAIF.Runway

/-! # Three intervals of capacity

The five entries of a radius are in the order D,V,U,W,S. The units are
millionths for these radii and ten-millionths for the stationary centers.
Time and concentration bounds in the questions use thousandths. Each
stage gives a step duration, number of steps, and number of Runge–Kutta
substeps for choosing the reference knots. The comparison test checks
the entire time and capacity rectangle between knots.
-/

namespace SAIF.Tube.Strip

def radii (d v u w s : ℕ) : Row Ball :=
  let r (n : ℕ) : Ball := ⟨Nat.mul n 1000000000000,0,0⟩
  ![r d, r v, r u, r w, r s]

def point (x y d z c : ℕ) : Row Ball :=
  let r (n : ℕ) : Ball := ⟨Nat.mul n 100000000000,0,0⟩
  ![r x, r y, r d, r z, r c]

/-- At the occasional change of center, allow an extra hundredth of a
millionth in each coordinate. Both endpoints must pass the inclusion. -/
def joint (a b r : Row Ball) : Pair :=
  ⟨a,b,fun i => r i + ⟨10000000000,0,0⟩⟩

def knot (x y d z c : ℕ) : Row Ball :=
  let v (n : ℕ) : Ball := ⟨Nat.mul n 1000000000,0,0⟩
  ![v x,v y,v d,v z,v c]

def small : List Window :=
  [⟨0,900,.output,1760,1950⟩,
   ⟨0,900,.difference,2400,3000⟩,
   ⟨0,900,.sensor,75,100⟩,
   ⟨0,250,.output,1800,1950⟩,
   ⟨900,100000,.output,1800,1950⟩,
   ⟨0,100000,.total,1900,2200⟩]

def shape : List Window :=
  [⟨0,500,.falling,0,10000⟩,
   ⟨500,600,.turning,0,10000⟩,
   ⟨600,900,.rising,0,10000⟩,
   ⟨500,600,.output,1780,1820⟩,
   ⟨500,600,.total,1940,2000⟩,
   ⟨300,300,.output,1800,1900⟩,
   ⟨520,520,.falling,7,50⟩,
   ⟨600,600,.rising,4,40⟩,
   ⟨300,595,.turning,230,1100⟩,
   ⟨500,650,.turning,120,530⟩,
   ⟨500,800,.turning,20,530⟩,
   ⟨650,700,.rising,18,60⟩,
   ⟨700,750,.rising,29,70⟩,
   ⟨750,900,.rising,38,100⟩,
   ⟨300,900,.precursor,1920,2000⟩,
   ⟨300,900,.output,1760,1850⟩,
   ⟨300,900,.total,1930,2100⟩]

def broad : Family := ⟨false,0,3300,small⟩
def narrow : Family := ⟨false,3300,3600,small ++ shape⟩

def zeroPoint := point 19264163 19264163 24527911 943974 0
def leftPoint := point 19632190 19225826 25805801 898673 2031819
def rightPoint := point 19665525 19222251 25924974 894653 2216371

def broadFront : List Step :=
  stage 25 4 2 (radii 4896 791 334 18 392) ++
  stage 50 4 3 (radii 5108 947 544 67 2434) ++
  stage 100 6 4 (radii 5994 1687 1501 159 2514)

def p09 := knot 1956166876 1817575128 2541064990 86387053 185622454
def p45 := knot 1974786958 1932324507 2621334939 88976272 203523121
def p75 := knot 1966491119 1927816043 2594490338 89648348 203420495

def broad09 := joint (knot 1926416280 1926416295 2452791072 94397429 0)
  p09 (radii 5994 1687 1501 159 2514)

def broadMiddle : List Step :=
  stage 150 8 4 (radii 7861 3987 3494 202 1154) ++
  stage 300 8 6 (radii 11702 6342 4135 173 611)

def broad45 := joint (knot 1926416262 1926416263 2452791055 94397428 0)
  p45 (radii 11702 6342 4135 173 611)

def broadBack : List Step :=
  stage 500 6 8 (radii 16507 5084 3205 142 539)

def broad75 := joint (knot 1926416266 1926416265 2452791069 94397428 0)
  p75 (radii 16507 5084 3205 142 539)

def broadLast : List Step :=
  stage 1000 4 15 (radii 11931 3893 2466 112 421)

def broadTail : Pair :=
  ⟨zeroPoint,leftPoint,radii 14593 3992 2547 148 499⟩

def narrowFront : List Step :=
  stage 25 4 2 (radii 4868 780 317 13 111) ++
  stage 50 4 3 (radii 4643 754 325 15 227)

def narrow03 := joint (knot 1931928884 1821622310 2472001504 89385216 120405181)
  (knot 1932426552 1812390333 2473708076 88943907 131024686)
  (radii 4643 754 325 15 227)

def narrowDip : List Step :=
  stage 50 4 2 (radii 4433 733 334 17 225) ++
  stage 25 4 1 (radii 4331 723 338 18 213) ++
  stage 50 6 2 (radii 4045 699 350 20 180)

def narrow09 := joint p09 (knot 1958820062 1808014168 2548824891 85704705 201950323)
  (radii 4045 699 350 20 180)

def narrowMiddle : List Step :=
  stage 150 8 4 (radii 3287 727 394 18 123) ++
  stage 300 8 6 (radii 2346 575 295 12 82)

def narrow45 := joint p45 (knot 1979083224 1932674792 2636827916 88501244 222034621)
  (radii 2346 575 295 12 82)

def narrowBack : List Step :=
  stage 500 6 8 (radii 1618 413 208 8 59)

def narrow75 := joint p75 (knot 1970130759 1927916193 2607801070 89224827 221919818)
  (radii 1618 413 208 8 59)

def narrowLast : List Step :=
  stage 1000 4 15 (radii 1090 296 150 6 43)

def narrowTail : Pair :=
  ⟨leftPoint,rightPoint,radii 4071 483 275 43 131⟩


/-- The five percent interval around capacity two. -/
def large : Family :=
  ⟨true,19000,21000,
    [⟨0,500,.falling,0,10000⟩,
     ⟨500,600,.turning,0,10000⟩,
     ⟨600,3000,.rising,0,10000⟩,
     ⟨0,100000,.output,1270,1950⟩,
     ⟨100,2600,.output,1270,1800⟩,
     ⟨3000,100000,.output,1800,1950⟩,
     ⟨13000,100000,.output,1880,1920⟩,
     ⟨500,600,.output,1270,1360⟩,
     ⟨0,600,.total,1900,2200⟩,
     ⟨500,600,.total,2050,2200⟩]⟩

def largeEntry : Box := ⟨waiting.center, radii 5001 1551 912 82 631⟩

def largeFront : List Step :=
  stage 20 5 2 (radii 5077 1580 1005 146 744) ++
  stage 50 4 4 (radii 5317 1756 1304 88 1101)

def large03 := joint (knot 1957092547 1399374375 2552995457 69206424 608644719)
  (knot 1960157163 1353811720 2562174737 67025138 661706195) (radii 5317 1756 1304 88 1101)

def largeDip : List Step :=
  stage 50 4 3 (radii 5578 1912 1532 59 1151) ++
  stage 25 4 1 (radii 5710 1993 1629 55 1142) ++
  stage 10 5 1 (towards 8 (radii 5710 1993 1629 55 1142) (radii 6281 2336 1991 60 1116)) ++
  stage 50 7 2 (radii 6281 2336 1991 60 1116)

def large10 := joint (knot 2099001923 1416542453 2942419327 58874403 945420794)
  (knot 2114429621 1373592859 2983761663 56349627 1025721739)
  (radii 6281 2336 1991 60 1116)

def largeRise : List Step :=
  stage 100 10 3 (radii 7751 3219 2622 50 828)

def large20 := joint (knot 2187067262 1678057857 3294237416 62286865 1078898057)
  (knot 2209326506 1649987253 3369163552 59943158 1180913453)
  (radii 7751 3219 2622 50 828)

def largeReturn : List Step :=
  stage 50 20 2 (radii 9221 3888 2459 52 606)

def large30 := joint (knot 2196511402 1830718325 3429587108 65321585 1135738995)
  (knot 2219899523 1814274263 3523829914 63073220 1249363724)
  (radii 9221 3888 2459 52 606)

def largeMiddle : List Step :=
  stage 200 10 5 (radii 12041 3382 1985 49 388)

def large50 := joint (knot 2171156332 1921957385 3440269282 68367920 1168240320)
  (knot 2193720911 1916357064 3548119020 66177697 1289470821)
  (radii 12041 3382 1985 49 388)

def largeBack : List Step :=
  stage 500 6 10 (radii 12321 2530 1527 37 283)

def large80 := joint (knot 2148464430 1919714882 3362077081 69835546 1169473969)
  (knot 2170448979 1917037889 3470903799 67638957 1291858997)
  (radii 12321 2530 1527 37 283)

def largeLast : List Step :=
  stage 1000 5 20 (radii 9182 1801 1130 31 207)

def largeTail : Pair :=
  ⟨point 21345455 19015679 32810693 708345 11648879,
   point 21558519 18985107 33829758 686790 12867061,
   radii 35320 2547 1727 80 361⟩

end SAIF.Tube.Strip
