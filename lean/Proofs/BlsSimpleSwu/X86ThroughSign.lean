import Proofs.BlsSimpleSwu.X86SignScalar
import Proofs.BlsSimpleSwu.X86SignFast
import Proofs.BlsSimpleSwu.X86Select

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def signBound (fast : Bool) :=
  if fast then BlsFp2Sgn0.X86_64.ADX.stepBound else BlsFp2Sgn0.X86_64.stepBound

def signRoom (fast : Bool) (base : Val) (authority : Authority) (cpu : Cpu) :=
  if fast then FastSign.Room base authority cpu else ScalarSign.Room base authority cpu

structure Signing (fast : Bool) (base : Val) extends TrialCall fast base where
  signs : ∀ y : Bool, signRoom fast (CallSite.signU.target fast base) authority (slots fast base (signSite y) cpu)

theorem paired_sign {y : Bool} (a b : Signing fast base) (same : SamePublic a.cpu b.cpu)
    (ha : SignReady base a.cpu s y) (hb : SignReady base b.cpu t y) :
    ∃ events outA outB, events.length ≤ 4 + signBound fast ∧
      Path fast base a.authority s events outA ∧ Path fast base b.authority t events outB ∧
      Signed base a.cpu s outA y ∧ Signed base b.cpu t outB y := by
  cases fast
  · exact ScalarSign.both a.gate b.gate same (a.signs y) (b.signs y) ha hb
  · exact FastSign.both a.gate b.gate same (a.signs y) (b.signs y) ha hb

variable {x y : Value}

theorem signU_ready (c : Signing fast base) (h : Selected base c.cpu s x y) : SignReady base c.cpu s false := by
  refine ⟨h.toLocalState,?_⟩
  change BlsFp6Mul.reduced (value c.cpu s .input)
  rw [parameter_read c.toInitial h.toLocalState]; exact c.canonical

structure SignedU (base : Val) (origin current : Cpu) (x y : Value) : Prop extends
    SignReady base origin current true where
  xValue : value origin current (.work 5) = x
  yValue : value origin current (.work 6) = y
  value : plan (parameter origin) = picked (parameter origin) x y
  signU : current.mem.readSize .q (signArea origin false).base = sign (parameter origin)

theorem after_signU (c : Signing fast base) (h : Selected base c.cpu s x y)
    (w : Signed base c.cpu s t false) : SignedU base c.cpu t x y := by
  have val := (w.work c.gate.geometry 6).trans h.yValue
  refine ⟨⟨w.toLocalState,?_⟩,(w.work c.gate.geometry 5).trans h.xValue,val,h.value,?_⟩
  · change BlsFp6Mul.reduced (value c.cpu t (.work 6))
    rw [val]; exact h.valid
  · rw [w.bit,signResult]
    change sign (value c.cpu s .input) = _
    rw [parameter_read c.toInitial h.toLocalState]

structure SignedPoint (base : Val) (origin current : Cpu) (x y : Value) : Prop extends
    LocalState base origin current 773 where
  xValue : value origin current (.work 5) = x
  yValue : value origin current (.work 6) = y
  valid : BlsFp6Mul.reduced y
  value : plan (parameter origin) = picked (parameter origin) x y
  signU : current.mem.readSize .q (signArea origin false).base = sign (parameter origin)
  signY : current.mem.readSize .q (signArea origin true).base = sign y

theorem after_signY (c : Signing fast base) (h : SignedU base c.cpu s x y)
    (w : Signed base c.cpu s t true) : SignedPoint base c.cpu t x y := by
  refine ⟨w.toLocalState,(w.work c.gate.geometry 5).trans h.xValue,(w.work c.gate.geometry 6).trans h.yValue,?_,h.value,?_,?_⟩
  · rw [← h.yValue]; exact h.canonical
  · refine Eq.trans ?_ h.signU
    have good : (signArea c.cpu false).Valid := regionSlice_valid _ 864 8 c.gate.geometry.layout_valid.work
      (by change 872 ≤ 880; decide)
    apply Mem.readN_congr
    intro j hj
    have hit := Crypto.ARM64.Imported.caller_region_contains_offset _ good j hj
    apply w.keep
    · exact fun e => c.gate.geometry.layout_valid.childWork _ ⟨e,sign_inside c.gate.geometry hit⟩
    · exact fun e => regionSlices_disjoint _ 864 8 872 8 c.gate.geometry.layout_valid.work
        (by decide) (by change 880 ≤ 880; decide) _ ⟨hit,e⟩
  · rw [w.bit,signResult]
    change sign (value c.cpu s (.work 6)) = _
    rw [h.yValue]

def signsBound (fast : Bool) := (4 + signBound fast) + (4 + signBound fast)

theorem through_sign (a b : Signing fast base) (same : SamePublic a.cpu b.cpu)
    (ha : Selected base a.cpu s x y) (hb : Selected base b.cpu t x y) :
    ∃ ev sa sb, ev.length ≤ signsBound fast ∧
      Path fast base a.authority s ev sa ∧ Path fast base b.authority t ev sb ∧
      SignedPoint base a.cpu sa x y ∧ SignedPoint base b.cpu sb x y := by
  obtain ⟨_,_,_,n,pa,pb,ua,ub⟩ := paired_sign a b same (signU_ready a ha) (signU_ready b hb)
  have ya := after_signU a ha ua
  have yb := after_signU b hb ub
  obtain ⟨_,_,_,m,qa,qb,wa,wb⟩ := paired_sign a b same ya.toSignReady yb.toSignReady
  refine ⟨_,_,_,?_,pa.append qa,pb.append qb,after_signY a ya wa,after_signY b yb wb⟩
  rw [List.length_append]
  exact Nat.add_le_add n m

#print axioms paired_sign
#print axioms signU_ready
#print axioms after_signU
#print axioms after_signY
#print axioms through_sign

end Crypto.BlsSimpleSwu.X86_64
