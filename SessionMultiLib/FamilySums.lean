/- ---------------------------------------------------------------------- -/
/- Session wiring for Multivariate/family_sums.ml.                        -/
/- ---------------------------------------------------------------------- -/
/- File: SessionMultiLib/FamilySums.lean

  The session half of the family_sums.ml translation: it supplies
  HolMultiLib.FamilySums's dependencies and exports every theorem by name.
  Importing this module is `needs "Multivariate/family_sums.ml"`: its own
  `needs` are its imports, and each bundle is built by `initialize` when the
  module is loaded, in file order.
-/

import SessionMultiLib.RealAnalysis
import HolMultiLib.FamilySums

open HolCore HolCore.Kernel

namespace SessionMultiLib.FamilySums

/- The theorem groups (names only; each group's names come from one file). -/

open Session in
def qsession : HolMultiLib.FamilySums.QSessionThms :=
  { CARD_CROSS, EXISTS_UNIQUE_THM, FINITE_IMAGE_INJ_GENERAL, FINITE_INT_SEG,
    INT_ABS_BOUNDS, INT_ABS_NEG, INT_ABS_POS, int_abs_th, INT_EQ_NEG2, INT_IMAGE,
    int_max_th, INT_NEG_NEG, INT_OF_NUM_OF_INT, LE_ADDR }

open SessionMultiLib.Topology in
def qtopology : HolMultiLib.FamilySums.QTopologyThms :=
  { SERIES_0, SERIES_ADD, SERIES_LIFT_ABSCONV_IMP_CONV, SUMMABLE_FROM_ELSEWHERE_EQ,
    SUMS_OFFSET }

open SessionMultiLib.ComplexAlgebra in
def qcomplexalgebra : HolMultiLib.FamilySums.QComplexAlgebraThms :=
  { CPRODUCT_IMAGE_GEN }

open SessionLibrary.Products in
def qproducts : HolMultiLib.FamilySums.QProductsThms :=
  { PRODUCT_SUPERSET_LE }

def deps : HolMultiLib.FamilySums.FamilySumsDeps where
  INT_RING t := ExceptT.mk (Session.INT_RING t)
  NUM_RING t := ExceptT.mk (Session.NUM_RING t)
  ra := SessionMultiLib.RealAnalysis.deps
  rza := SessionMultiLib.RealAnalysis.BRZA
  rzb := SessionMultiLib.RealAnalysis.BRZB
  rzc := SessionMultiLib.RealAnalysis.BRZC
  rzd := SessionMultiLib.RealAnalysis.BRZD
  rze := SessionMultiLib.RealAnalysis.BRZE
  rzf := SessionMultiLib.RealAnalysis.BRZF
  rzg := SessionMultiLib.RealAnalysis.BRZG
  rzh := SessionMultiLib.RealAnalysis.BRZH
  rzi := SessionMultiLib.RealAnalysis.BRZI
  rzj := SessionMultiLib.RealAnalysis.BRZJ
  rzk := SessionMultiLib.RealAnalysis.BRZK
  rzl := SessionMultiLib.RealAnalysis.BRZL
  rzm := SessionMultiLib.RealAnalysis.BRZM
  rzn := SessionMultiLib.RealAnalysis.BRZN
  rzo := SessionMultiLib.RealAnalysis.BRZO
  rzp := SessionMultiLib.RealAnalysis.BRZP
  rzq := SessionMultiLib.RealAnalysis.BRZQ
  rzr := SessionMultiLib.RealAnalysis.BRZR
  rzs := SessionMultiLib.RealAnalysis.BRZS
  rzt := SessionMultiLib.RealAnalysis.BRZT
  rzu := SessionMultiLib.RealAnalysis.BRZU
  rzv := SessionMultiLib.RealAnalysis.BRZV
  rzw := SessionMultiLib.RealAnalysis.BRZW
  rzx := SessionMultiLib.RealAnalysis.BRZX
  rzy := SessionMultiLib.RealAnalysis.BRZY
  rzz := SessionMultiLib.RealAnalysis.BRZZ
  rzaa := SessionMultiLib.RealAnalysis.BRZAA
  rzab := SessionMultiLib.RealAnalysis.BRZAB
  rzac := SessionMultiLib.RealAnalysis.BRZAC
  rzad := SessionMultiLib.RealAnalysis.BRZAD
  rzae := SessionMultiLib.RealAnalysis.BRZAE
  rzaf := SessionMultiLib.RealAnalysis.BRZAF
  rzag := SessionMultiLib.RealAnalysis.BRZAG
  rzah := SessionMultiLib.RealAnalysis.BRZAH
  rzai := SessionMultiLib.RealAnalysis.BRZAI
  rzaj := SessionMultiLib.RealAnalysis.BRZAJ
  rzak := SessionMultiLib.RealAnalysis.BRZAK
  rzal := SessionMultiLib.RealAnalysis.BRZAL
  rzam := SessionMultiLib.RealAnalysis.BRZAM
  rzan := SessionMultiLib.RealAnalysis.BRZAN
  rzao := SessionMultiLib.RealAnalysis.BRZAO
  rzap := SessionMultiLib.RealAnalysis.BRZAP
  rzaq := SessionMultiLib.RealAnalysis.BRZAQ
  rzar := SessionMultiLib.RealAnalysis.BRZAR
  rzas := SessionMultiLib.RealAnalysis.BRZAS
  rzat := SessionMultiLib.RealAnalysis.BRZAT
  rzau := SessionMultiLib.RealAnalysis.BRZAU
  rzav := SessionMultiLib.RealAnalysis.BRZAV
  rzaw := SessionMultiLib.RealAnalysis.BRZAW
  rzax := SessionMultiLib.RealAnalysis.BRZAX
  rzay := SessionMultiLib.RealAnalysis.BRZAY
  rzaz := SessionMultiLib.RealAnalysis.BRZAZ
  rzba := SessionMultiLib.RealAnalysis.BRZBA
  rzbb := SessionMultiLib.RealAnalysis.BRZBB
  rzbc := SessionMultiLib.RealAnalysis.BRZBC
  rzbd := SessionMultiLib.RealAnalysis.BRZBD
  rzbe := SessionMultiLib.RealAnalysis.BRZBE
  rzbf := SessionMultiLib.RealAnalysis.BRZBF
  rzbg := SessionMultiLib.RealAnalysis.BRZBG
  rzbh := SessionMultiLib.RealAnalysis.BRZBH
  rzbi := SessionMultiLib.RealAnalysis.BRZBI
  rzbj := SessionMultiLib.RealAnalysis.BRZBJ
  rzbk := SessionMultiLib.RealAnalysis.BRZBK
  rzbl := SessionMultiLib.RealAnalysis.BRZBL
  rzbm := SessionMultiLib.RealAnalysis.BRZBM
  rzbn := SessionMultiLib.RealAnalysis.BRZBN
  rzbo := SessionMultiLib.RealAnalysis.BRZBO
  rzbp := SessionMultiLib.RealAnalysis.BRZBP
  rzbq := SessionMultiLib.RealAnalysis.BRZBQ
  rzbr := SessionMultiLib.RealAnalysis.BRZBR
  rzbs := SessionMultiLib.RealAnalysis.BRZBS
  rzbt := SessionMultiLib.RealAnalysis.BRZBT
  rzbu := SessionMultiLib.RealAnalysis.BRZBU
  rzbv := SessionMultiLib.RealAnalysis.BRZBV
  rzbw := SessionMultiLib.RealAnalysis.BRZBW
  rzbx := SessionMultiLib.RealAnalysis.BRZBX
  rzby := SessionMultiLib.RealAnalysis.BRZBY
  rzbz := SessionMultiLib.RealAnalysis.BRZBZ
  rzca := SessionMultiLib.RealAnalysis.BRZCA
  rzcb := SessionMultiLib.RealAnalysis.BRZCB
  rzcc := SessionMultiLib.RealAnalysis.BRZCC
  rzcd := SessionMultiLib.RealAnalysis.BRZCD
  qsession := qsession
  qtopology := qtopology
  qcomplexalgebra := qcomplexalgebra
  qproducts := qproducts

private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in family_sums.ml order. -/

initialize BFSA : HolMultiLib.FamilySums.FSA ←
  ioB "setupFSA" (HolMultiLib.FamilySums.setupFSA deps).run

-- FSA
def family_sums : thm := BFSA.family_sums
def family_sum : thm := BFSA.family_sum
def family_summable : thm := BFSA.family_summable
def FAMILY_SUMS_UNIQUE : thm := BFSA.FAMILY_SUMS_UNIQUE
def FAMILY_SUM_UNIQUE : thm := BFSA.FAMILY_SUM_UNIQUE
def FAMILY_SUMS_SUMMABLE : thm := BFSA.FAMILY_SUMS_SUMMABLE
def FAMILY_SUMS_FAMILY_SUM : thm := BFSA.FAMILY_SUMS_FAMILY_SUM
def FAMILY_SUMS_FINITE : thm := BFSA.FAMILY_SUMS_FINITE
def FAMILY_SUMS_FINITE_EQ : thm := BFSA.FAMILY_SUMS_FINITE_EQ
def FAMILY_SUM_FINITE : thm := BFSA.FAMILY_SUM_FINITE
def FAMILY_SUMMABLE_FINITE : thm := BFSA.FAMILY_SUMMABLE_FINITE
def FAMILY_SUMS_TRIVIAL : thm := BFSA.FAMILY_SUMS_TRIVIAL
def FAMILY_SUM_TRIVIAL : thm := BFSA.FAMILY_SUM_TRIVIAL
def FAMILY_SUMMABLE_TRIVIAL : thm := BFSA.FAMILY_SUMMABLE_TRIVIAL
def FAMILY_SUMS_SING : thm := BFSA.FAMILY_SUMS_SING
def FAMILY_SUM_SING : thm := BFSA.FAMILY_SUM_SING
def FAMILY_SUMMABLE_SING : thm := BFSA.FAMILY_SUMMABLE_SING
def FAMILY_SUMS_EQ : thm := BFSA.FAMILY_SUMS_EQ
def FAMILY_SUMS_IFF : thm := BFSA.FAMILY_SUMS_IFF
def FAMILY_SUM_EQ : thm := BFSA.FAMILY_SUM_EQ
def FAMILY_SUMMABLE_IFF : thm := BFSA.FAMILY_SUMMABLE_IFF
def FAMILY_SUMMABLE_EQ : thm := BFSA.FAMILY_SUMMABLE_EQ
def FAMILY_SUMS_0 : thm := BFSA.FAMILY_SUMS_0
def FAMILY_SUM_0 : thm := BFSA.FAMILY_SUM_0
def FAMILY_SUMMABLE_0 : thm := BFSA.FAMILY_SUMMABLE_0
def FAMILY_SUMS_EQ_0 : thm := BFSA.FAMILY_SUMS_EQ_0
def FAMILY_SUM_EQ_0 : thm := BFSA.FAMILY_SUM_EQ_0
def FAMILY_SUMMABLE_EQ_0 : thm := BFSA.FAMILY_SUMMABLE_EQ_0
def FAMILY_SUMS_SUPERSET : thm := BFSA.FAMILY_SUMS_SUPERSET
def FAMILY_SUM_SUPERSET : thm := BFSA.FAMILY_SUM_SUPERSET
def FAMILY_SUMMABLE_SUPERSET : thm := BFSA.FAMILY_SUMMABLE_SUPERSET
def FAMILY_SUMS_FINITE_SUPPORT : thm := BFSA.FAMILY_SUMS_FINITE_SUPPORT
def FAMILY_SUM_FINITE_SUPPORT : thm := BFSA.FAMILY_SUM_FINITE_SUPPORT
def FAMILY_SUMMABLE_FINITE_SUPPORT : thm := BFSA.FAMILY_SUMMABLE_FINITE_SUPPORT
def FAMILY_SUMS_RESTRICT : thm := BFSA.FAMILY_SUMS_RESTRICT
def FAMILY_SUM_RESTRICT : thm := BFSA.FAMILY_SUM_RESTRICT
def FAMILY_SUMMABLE_RESTRICT : thm := BFSA.FAMILY_SUMMABLE_RESTRICT

initialize BFSB : HolMultiLib.FamilySums.FSB ←
  ioB "setupFSB" (HolMultiLib.FamilySums.setupFSB deps BFSA).run

-- FSB
def FAMILY_SUMS_IN_CLOSED_SET : thm := BFSB.FAMILY_SUMS_IN_CLOSED_SET
def FAMILY_SUMS_DIST_LE : thm := BFSB.FAMILY_SUMS_DIST_LE
def FAMILY_SUMS_ADD : thm := BFSB.FAMILY_SUMS_ADD
def FAMILY_SUMS_LINEAR : thm := BFSB.FAMILY_SUMS_LINEAR
def FAMILY_SUMS_CMUL : thm := BFSB.FAMILY_SUMS_CMUL
def FAMILY_SUMS_NEG : thm := BFSB.FAMILY_SUMS_NEG
def FAMILY_SUMS_SUB : thm := BFSB.FAMILY_SUMS_SUB
def FAMILY_SUMS_VSUM : thm := BFSB.FAMILY_SUMS_VSUM
def FAMILY_SUMMABLE_ADD : thm := BFSB.FAMILY_SUMMABLE_ADD
def FAMILY_SUMMABLE_LINEAR : thm := BFSB.FAMILY_SUMMABLE_LINEAR
def FAMILY_SUMMABLE_CMUL : thm := BFSB.FAMILY_SUMMABLE_CMUL
def FAMILY_SUMMABLE_NEG : thm := BFSB.FAMILY_SUMMABLE_NEG
def FAMILY_SUMMABLE_SUB : thm := BFSB.FAMILY_SUMMABLE_SUB
def FAMILY_SUMMABLE_VSUM : thm := BFSB.FAMILY_SUMMABLE_VSUM
def FAMILY_SUM_ADD : thm := BFSB.FAMILY_SUM_ADD
def FAMILY_SUM_LINEAR : thm := BFSB.FAMILY_SUM_LINEAR
def FAMILY_SUM_CMUL : thm := BFSB.FAMILY_SUM_CMUL
def FAMILY_SUM_NEG : thm := BFSB.FAMILY_SUM_NEG
def FAMILY_SUM_SUB : thm := BFSB.FAMILY_SUM_SUB
def FAMILY_SUM_VSUM : thm := BFSB.FAMILY_SUM_VSUM
def FAMILY_SUMS_COMPLEX_LMUL : thm := BFSB.FAMILY_SUMS_COMPLEX_LMUL
def FAMILY_SUMS_COMPLEX_RMUL : thm := BFSB.FAMILY_SUMS_COMPLEX_RMUL
def FAMILY_SUMS_COMPLEX_DIV : thm := BFSB.FAMILY_SUMS_COMPLEX_DIV
def FAMILY_SUMS_CNJ : thm := BFSB.FAMILY_SUMS_CNJ
def FAMILY_SUMS_RE : thm := BFSB.FAMILY_SUMS_RE
def FAMILY_SUMS_IM : thm := BFSB.FAMILY_SUMS_IM
def FAMILY_SUMS_CX : thm := BFSB.FAMILY_SUMS_CX
def FAMILY_SUMS_REAL : thm := BFSB.FAMILY_SUMS_REAL
def FAMILY_SUMMABLE_COMPLEX_LMUL : thm := BFSB.FAMILY_SUMMABLE_COMPLEX_LMUL
def FAMILY_SUMMABLE_COMPLEX_RMUL : thm := BFSB.FAMILY_SUMMABLE_COMPLEX_RMUL
def FAMILY_SUMMABLE_COMPLEX_DIV : thm := BFSB.FAMILY_SUMMABLE_COMPLEX_DIV
def FAMILY_SUMMABLE_CNJ : thm := BFSB.FAMILY_SUMMABLE_CNJ
def FAMILY_SUMMABLE_RE : thm := BFSB.FAMILY_SUMMABLE_RE
def FAMILY_SUMMABLE_IM : thm := BFSB.FAMILY_SUMMABLE_IM
def FAMILY_SUM_COMPLEX_LMUL : thm := BFSB.FAMILY_SUM_COMPLEX_LMUL
def FAMILY_SUM_COMPLEX_RMUL : thm := BFSB.FAMILY_SUM_COMPLEX_RMUL
def FAMILY_SUM_COMPLEX_DIV : thm := BFSB.FAMILY_SUM_COMPLEX_DIV
def FAMILY_SUM_CNJ : thm := BFSB.FAMILY_SUM_CNJ
def FAMILY_SUM_RE : thm := BFSB.FAMILY_SUM_RE
def FAMILY_SUM_IM : thm := BFSB.FAMILY_SUM_IM
def FAMILY_SUM_CX : thm := BFSB.FAMILY_SUM_CX

initialize BFSC : HolMultiLib.FamilySums.FSC ←
  ioB "setupFSC" (HolMultiLib.FamilySums.setupFSC deps BFSA BFSB).run

-- FSC
def FAMILY_SUMMABLE_CAUCHY : thm := BFSC.FAMILY_SUMMABLE_CAUCHY
def FAMILY_SUMMABLE_BOUNDED : thm := BFSC.FAMILY_SUMMABLE_BOUNDED
def FAMILY_SUMMABLE_SUBSET : thm := BFSC.FAMILY_SUMMABLE_SUBSET
def FAMILY_SUMMABLE_NORM : thm := BFSC.FAMILY_SUMMABLE_NORM
def FAMILY_SUMMABLE_CX : thm := BFSC.FAMILY_SUMMABLE_CX
def FAMILY_SUMMABLE_COMPARISON : thm := BFSC.FAMILY_SUMMABLE_COMPARISON
def FAMILY_SUMS_DROP_POS : thm := BFSC.FAMILY_SUMS_DROP_POS
def FAMILY_SUMS_DROP_LE : thm := BFSC.FAMILY_SUMS_DROP_LE
def FAMILY_SUMS_DROP_PARTIAL_LE : thm := BFSC.FAMILY_SUMS_DROP_PARTIAL_LE
def FAMILY_SUMMABLE_POS : thm := BFSC.FAMILY_SUMMABLE_POS
def FAMILY_SUM_POS_SUP : thm := BFSC.FAMILY_SUM_POS_SUP
def FAMILY_SUMS_BOUND : thm := BFSC.FAMILY_SUMS_BOUND
def FAMILY_SUM_NORM : thm := BFSC.FAMILY_SUM_NORM
def FAMILY_SUM_NORM_LE : thm := BFSC.FAMILY_SUM_NORM_LE
def FAMILY_SUMMABLE_FINITE_NORM_GE : thm := BFSC.FAMILY_SUMMABLE_FINITE_NORM_GE
def FAMILY_SUMMABLE_COUNTABLE_SUPPORT : thm := BFSC.FAMILY_SUMMABLE_COUNTABLE_SUPPORT

initialize BFSD : HolMultiLib.FamilySums.FSD ←
  ioB "setupFSD" (HolMultiLib.FamilySums.setupFSD deps BFSA BFSB BFSC).run

-- FSD
def FAMILY_SUM_COMPARISON_UNIFORM : thm := BFSD.FAMILY_SUM_COMPARISON_UNIFORM
def FAMILY_SUM_DOMINATED_CONVERGENCE : thm := BFSD.FAMILY_SUM_DOMINATED_CONVERGENCE
def FAMILY_SUMS_REINDEX : thm := BFSD.FAMILY_SUMS_REINDEX
def FAMILY_SUM_REINDEX : thm := BFSD.FAMILY_SUM_REINDEX
def FAMILY_SUMMABLE_REINDEX : thm := BFSD.FAMILY_SUMMABLE_REINDEX
def FAMILY_SUMS_BIJECTION : thm := BFSD.FAMILY_SUMS_BIJECTION
def FAMILY_SUM_BIJECTION : thm := BFSD.FAMILY_SUM_BIJECTION
def FAMILY_SUMMABLE_BIJECTION : thm := BFSD.FAMILY_SUMMABLE_BIJECTION
def FAMILY_SUMS_UNION : thm := BFSD.FAMILY_SUMS_UNION
def FAMILY_SUMMABLE_UNION : thm := BFSD.FAMILY_SUMMABLE_UNION
def FAMILY_SUM_UNION : thm := BFSD.FAMILY_SUM_UNION
def FAMILY_SUMS_UNIONS : thm := BFSD.FAMILY_SUMS_UNIONS
def FAMILY_SUMMABLE_UNIONS : thm := BFSD.FAMILY_SUMMABLE_UNIONS
def FAMILY_SUM_UNIONS : thm := BFSD.FAMILY_SUM_UNIONS
def FAMILY_SUMS_DIFF : thm := BFSD.FAMILY_SUMS_DIFF
def FAMILY_SUM_DIFF : thm := BFSD.FAMILY_SUM_DIFF
def FAMILY_SUMS_INSERT : thm := BFSD.FAMILY_SUMS_INSERT
def FAMILY_SUMMABLE_INSERT : thm := BFSD.FAMILY_SUMMABLE_INSERT
def FAMILY_SUM_INSERT : thm := BFSD.FAMILY_SUM_INSERT
def FAMILY_SUMS_DELETE : thm := BFSD.FAMILY_SUMS_DELETE
def FAMILY_SUMMABLE_DELETE : thm := BFSD.FAMILY_SUMMABLE_DELETE
def FAMILY_SUM_DELETE : thm := BFSD.FAMILY_SUM_DELETE

initialize BFSE : HolMultiLib.FamilySums.FSE ←
  ioB "setupFSE" (HolMultiLib.FamilySums.setupFSE deps BFSA BFSB BFSC BFSD).run

-- FSE
def FAMILY_SUMS_FIBRES_FINITE : thm := BFSE.FAMILY_SUMS_FIBRES_FINITE
def FAMILY_SUMS_PARTITION : thm := BFSE.FAMILY_SUMS_PARTITION
def FAMILY_SUM_PARTITION : thm := BFSE.FAMILY_SUM_PARTITION
def FAMILY_SUMMABLE_PARTITION : thm := BFSE.FAMILY_SUMMABLE_PARTITION
def FAMILY_SUMMABLE_PARTITION_EQ : thm := BFSE.FAMILY_SUMMABLE_PARTITION_EQ
def FAMILY_SUM_FIBRE_FST : thm := BFSE.FAMILY_SUM_FIBRE_FST
def FAMILY_SUM_FIBRE_SND : thm := BFSE.FAMILY_SUM_FIBRE_SND
def FAMILY_SUMS_FST : thm := BFSE.FAMILY_SUMS_FST
def FAMILY_SUMS_SND : thm := BFSE.FAMILY_SUMS_SND
def FAMILY_SUM_FST : thm := BFSE.FAMILY_SUM_FST
def FAMILY_SUM_SND : thm := BFSE.FAMILY_SUM_SND
def FAMILY_SUM_SWAP : thm := BFSE.FAMILY_SUM_SWAP
def FAMILY_SUMMABLE_ROW : thm := BFSE.FAMILY_SUMMABLE_ROW
def FAMILY_SUMMABLE_COLUMN : thm := BFSE.FAMILY_SUMMABLE_COLUMN
def FAMILY_SUMMABLE_PRODUCT : thm := BFSE.FAMILY_SUMMABLE_PRODUCT
def FAMILY_SUMMABLE_PRODUCT_EQ : thm := BFSE.FAMILY_SUMMABLE_PRODUCT_EQ
def FAMILY_SUMS_BILINEAR : thm := BFSE.FAMILY_SUMS_BILINEAR
def FAMILY_SUMS_COMPLEX_MUL : thm := BFSE.FAMILY_SUMS_COMPLEX_MUL
def FAMILY_SUMMABLE_COMPLEX_MUL : thm := BFSE.FAMILY_SUMMABLE_COMPLEX_MUL
def FAMILY_SUM_COMPLEX_MUL : thm := BFSE.FAMILY_SUM_COMPLEX_MUL
def FAMILY_SUMS_MUL : thm := BFSE.FAMILY_SUMS_MUL

initialize BFSF : HolMultiLib.FamilySums.FSF ←
  ioB "setupFSF" (HolMultiLib.FamilySums.setupFSF deps BFSA BFSC BFSD).run

-- FSF
def FAMILY_SUMS_SERIES : thm := BFSF.FAMILY_SUMS_SERIES
def FAMILY_SUMMABLE_SERIES : thm := BFSF.FAMILY_SUMMABLE_SERIES
def FAMILY_SUMMABLE_COMPARISON_SERIES : thm := BFSF.FAMILY_SUMMABLE_COMPARISON_SERIES
def FAMILY_SUMS_SERIES_EQ : thm := BFSF.FAMILY_SUMS_SERIES_EQ
def FAMILY_SUM_INFSUM : thm := BFSF.FAMILY_SUM_INFSUM
def FAMILY_SUMMABLE_INT : thm := BFSF.FAMILY_SUMMABLE_INT
def FAMILY_SUM_INT : thm := BFSF.FAMILY_SUM_INT
def FAMILY_SUMS_INT : thm := BFSF.FAMILY_SUMS_INT
def FAMILY_SUMS_INT_SERIES : thm := BFSF.FAMILY_SUMS_INT_SERIES
def symmetric_sums : thm := BFSF.symmetric_sums
def symmetric_sum : thm := BFSF.symmetric_sum
def symmetric_summable : thm := BFSF.symmetric_summable
def FINITE_INT_ABS_LE : thm := BFSF.FINITE_INT_ABS_LE
def FINITE_INT_ABS_LE_RESTRICT : thm := BFSF.FINITE_INT_ABS_LE_RESTRICT
def FINITE_INT_BOUNDED : thm := BFSF.FINITE_INT_BOUNDED
def SYMMETRIC_SUMS_UNIQUE : thm := BFSF.SYMMETRIC_SUMS_UNIQUE
def SYMMETRIC_SUM_UNIQUE : thm := BFSF.SYMMETRIC_SUM_UNIQUE
def SYMMETRIC_SUMS_SUMMABLE : thm := BFSF.SYMMETRIC_SUMS_SUMMABLE
def SYMMETRIC_SUMS_SYMMETRIC_SUM : thm := BFSF.SYMMETRIC_SUMS_SYMMETRIC_SUM
def SYMMETRIC_SUMS_EQ : thm := BFSF.SYMMETRIC_SUMS_EQ
def SYMMETRIC_SUMS_RESTRICT : thm := BFSF.SYMMETRIC_SUMS_RESTRICT
def SYMMETRIC_SUMS_0 : thm := BFSF.SYMMETRIC_SUMS_0
def SYMMETRIC_SUMS_LINEAR : thm := BFSF.SYMMETRIC_SUMS_LINEAR
def SYMMETRIC_SUMS_ADD : thm := BFSF.SYMMETRIC_SUMS_ADD
def SYMMETRIC_SUMS_SUB : thm := BFSF.SYMMETRIC_SUMS_SUB
def SYMMETRIC_SUMS_NEG : thm := BFSF.SYMMETRIC_SUMS_NEG
def SYMMETRIC_SUMS_CMUL : thm := BFSF.SYMMETRIC_SUMS_CMUL
def SYMMETRIC_SUMS_COMPLEX_LMUL : thm := BFSF.SYMMETRIC_SUMS_COMPLEX_LMUL
def SYMMETRIC_SUMS_COMPLEX_RMUL : thm := BFSF.SYMMETRIC_SUMS_COMPLEX_RMUL
def SYMMETRIC_SUMS_COMPLEX_DIV : thm := BFSF.SYMMETRIC_SUMS_COMPLEX_DIV
def SYMMETRIC_SUMS_REFLECT : thm := BFSF.SYMMETRIC_SUMS_REFLECT
def SYMMETRIC_SUMS_REFLECT_UNIV : thm := BFSF.SYMMETRIC_SUMS_REFLECT_UNIV
def FAMILY_SUMS_IMP_SYMMETRIC_SUMS : thm := BFSF.FAMILY_SUMS_IMP_SYMMETRIC_SUMS
def FAMILY_SUM_SYMMETRIC_SUM : thm := BFSF.FAMILY_SUM_SYMMETRIC_SUM
def FAMILY_SUMS_SYMMETRIC_SUMS_EQ : thm := BFSF.FAMILY_SUMS_SYMMETRIC_SUMS_EQ
def SYMMETRIC_SUMS_FINITE : thm := BFSF.SYMMETRIC_SUMS_FINITE
def VSUM_INT_ABS_LE : thm := BFSF.VSUM_INT_ABS_LE
def SYMMETRIC_SUMS_SERIES : thm := BFSF.SYMMETRIC_SUMS_SERIES
def SYMMETRIC_SUMS_SERIES_ALT : thm := BFSF.SYMMETRIC_SUMS_SERIES_ALT
def SYMMETRIC_SUMS_TELESCOPE : thm := BFSF.SYMMETRIC_SUMS_TELESCOPE
def SERIES_IMP_SYMMETRIC_SUMS : thm := BFSF.SERIES_IMP_SYMMETRIC_SUMS

initialize BFSG : HolMultiLib.FamilySums.FSG ←
  ioB "setupFSG" (HolMultiLib.FamilySums.setupFSG deps BFSA BFSD BFSE BFSF).run

-- FSG
def SYMMETRIC_SUMS_ODD : thm := BFSG.SYMMETRIC_SUMS_ODD
def FAMILY_SUMS_REFLECT : thm := BFSG.FAMILY_SUMS_REFLECT
def FAMILY_SUMS_REFLECT_UNIV : thm := BFSG.FAMILY_SUMS_REFLECT_UNIV
def FAMILY_SUMS_FST_SYMMETRIC_SUMS : thm := BFSG.FAMILY_SUMS_FST_SYMMETRIC_SUMS
def FAMILY_SUMS_SND_SYMMETRIC_SUMS : thm := BFSG.FAMILY_SUMS_SND_SYMMETRIC_SUMS
def family_products : thm := BFSG.family_products
def family_product : thm := BFSG.family_product
def family_multipliable : thm := BFSG.family_multipliable
def FAMILY_PRODUCTS_UNIQUE : thm := BFSG.FAMILY_PRODUCTS_UNIQUE
def FAMILY_PRODUCT_UNIQUE : thm := BFSG.FAMILY_PRODUCT_UNIQUE
def FAMILY_PRODUCTS_MULTIPLIABLE : thm := BFSG.FAMILY_PRODUCTS_MULTIPLIABLE
def FAMILY_PRODUCTS_FAMILY_PRODUCT : thm := BFSG.FAMILY_PRODUCTS_FAMILY_PRODUCT
def FAMILY_PRODUCTS_FINITE : thm := BFSG.FAMILY_PRODUCTS_FINITE
def FAMILY_PRODUCTS_FINITE_EQ : thm := BFSG.FAMILY_PRODUCTS_FINITE_EQ
def FAMILY_PRODUCT_FINITE : thm := BFSG.FAMILY_PRODUCT_FINITE
def FAMILY_MULTIPLIABLE_FINITE : thm := BFSG.FAMILY_MULTIPLIABLE_FINITE
def FAMILY_PRODUCTS_EQ : thm := BFSG.FAMILY_PRODUCTS_EQ
def FAMILY_PRODUCTS_IFF : thm := BFSG.FAMILY_PRODUCTS_IFF
def FAMILY_PRODUCT_EQ : thm := BFSG.FAMILY_PRODUCT_EQ
def FAMILY_MULTIPLIABLE_IFF : thm := BFSG.FAMILY_MULTIPLIABLE_IFF
def FAMILY_MULTIPLIABLE_EQ : thm := BFSG.FAMILY_MULTIPLIABLE_EQ
def FAMILY_PRODUCTS_1 : thm := BFSG.FAMILY_PRODUCTS_1
def FAMILY_PRODUCT_1 : thm := BFSG.FAMILY_PRODUCT_1
def FAMILY_MULTIPLIABLE_1 : thm := BFSG.FAMILY_MULTIPLIABLE_1
def FAMILY_PRODUCTS_ZERO_FACTOR : thm := BFSG.FAMILY_PRODUCTS_ZERO_FACTOR
def FAMILY_PRODUCTS_MUL : thm := BFSG.FAMILY_PRODUCTS_MUL
def FAMILY_MULTIPLIABLE_MUL : thm := BFSG.FAMILY_MULTIPLIABLE_MUL
def FAMILY_PRODUCT_MUL : thm := BFSG.FAMILY_PRODUCT_MUL
def FAMILY_PRODUCTS_CEXP : thm := BFSG.FAMILY_PRODUCTS_CEXP
def FAMILY_MULTIPLIABLE_CEXP : thm := BFSG.FAMILY_MULTIPLIABLE_CEXP
def FAMILY_PRODUCT_CEXP : thm := BFSG.FAMILY_PRODUCT_CEXP
def FAMILY_MULTIPLIABLE_CAUCHY : thm := BFSG.FAMILY_MULTIPLIABLE_CAUCHY

initialize BFSH : HolMultiLib.FamilySums.FSH ←
  ioB "setupFSH" (HolMultiLib.FamilySums.setupFSH deps BFSC BFSG).run

-- FSH
def FAMILY_PRODUCTS_ABSCONV : thm := BFSH.FAMILY_PRODUCTS_ABSCONV
def FAMILY_MULTIPLIABLE_ABSCONV : thm := BFSH.FAMILY_MULTIPLIABLE_ABSCONV
def FAMILY_PRODUCTS_REINDEX : thm := BFSH.FAMILY_PRODUCTS_REINDEX
def FAMILY_PRODUCT_REINDEX : thm := BFSH.FAMILY_PRODUCT_REINDEX
def FAMILY_MULTIPLIABLE_REINDEX : thm := BFSH.FAMILY_MULTIPLIABLE_REINDEX

initialize BFSI : HolMultiLib.FamilySums.FSI ←
  ioB "setupFSI" (HolMultiLib.FamilySums.setupFSI deps BFSG).run

-- FSI
def FAMILY_PRODUCTS_FIBRES_FINITE : thm := BFSI.FAMILY_PRODUCTS_FIBRES_FINITE
def FAMILY_PRODUCTS_DIFF_FINITE : thm := BFSI.FAMILY_PRODUCTS_DIFF_FINITE
def FAMILY_PRODUCTS_POS_SUP : thm := BFSI.FAMILY_PRODUCTS_POS_SUP
def FAMILY_MULTIPLIABLE_POS : thm := BFSI.FAMILY_MULTIPLIABLE_POS
def FAMILY_PRODUCT_POS_SUP : thm := BFSI.FAMILY_PRODUCT_POS_SUP
def FAMILY_PRODUCTS_POS_PARTIAL_LE : thm := BFSI.FAMILY_PRODUCTS_POS_PARTIAL_LE
def FAMILY_PRODUCTS_SEQUENTIALLY : thm := BFSI.FAMILY_PRODUCTS_SEQUENTIALLY

initialize BFSJ : HolMultiLib.FamilySums.FSJ ←
  ioB "setupFSJ" (HolMultiLib.FamilySums.setupFSJ deps BFSA BFSD BFSE BFSF).run

-- FSJ
def INT_ABS_LE_SUC_INSERT : thm := BFSJ.INT_ABS_LE_SUC_INSERT
def CARD_INT_ABS_LE : thm := BFSJ.CARD_INT_ABS_LE
def INT_SHELL : thm := BFSJ.INT_SHELL
def FINITE_INT_SHELL : thm := BFSJ.FINITE_INT_SHELL
def CARD_INT_SHELL : thm := BFSJ.CARD_INT_SHELL
def NUM_POW_INV_BOUND : thm := BFSJ.NUM_POW_INV_BOUND
def FAMILY_SUMMABLE_INT_PAIRS : thm := BFSJ.FAMILY_SUMMABLE_INT_PAIRS
def NORM_LATTICE_POINT_LOWER_BOUND : thm := BFSJ.NORM_LATTICE_POINT_LOWER_BOUND
def FAMILY_SUMS_INT_PAIRS_UNIMODULAR : thm := BFSJ.FAMILY_SUMS_INT_PAIRS_UNIMODULAR
def FAMILY_SUM_INT_PAIRS_UNIMODULAR : thm := BFSJ.FAMILY_SUM_INT_PAIRS_UNIMODULAR
def FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR : thm := BFSJ.FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR

/-- `needs "Multivariate/family_sums.ml"`: importing this module has built every
    bundle; this is a no-op kept for symmetry with the other wiring files. -/
def ensureFamilySums : IO Unit := pure ()

end SessionMultiLib.FamilySums
