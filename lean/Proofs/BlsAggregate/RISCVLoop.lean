import Proofs.BlsAggregate.RISCVAdd
import Proofs.BlsAggregate.RISCVLaunchTrace
import Proofs.BlsAggregate.RISCVRotationPath
import Proofs.BlsAggregate.RISCVImage
import Proofs.BlsAggregate.Fold

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

def Reached (o s : CPU) := Stable o s

structure Public (o b : CPU) : Prop where
  pc : o.pc = b.pc
  stack : o.reg 2#5 = b.reg 2#5
  layout : header o = header b
  dest : (output o).base = (output b).base

structure LoopResources (o : CPU) : Prop where
  placed : Placed o
  code : TextImage riscvInstructions o.pc o
  aligned : o.pc.toNat % 2 = 0
  parse : ∀ {s i k p}, Reached o s → i < (header o).count → Parsing o i k p s →
    ∃ c : BlsG2Uncompress.RISCV64.Invocation (Child.parse.receiver o.pc), c.cpu = s
  add : ∀ {s i p q}, Reached o s → Summing o i p q s →
    ∃ c : BlsG2Add.RISCV64.Caller (Child.add.receiver o.pc), c.cpu = s

def model (o : CPU) : LoopModel CPU (List Access) where
  path := Run
  append := fun l r => l.append r
  ready := fun i ks p s => Reached o s ∧ RoundReady o i ks p s
  done := fun result s => Reached o s ∧ match result with
    | .ok p => Compressing o p s
    | .error _ => Rejected o s
  nil := fun _ => ⟨.nil _,fun _ _ => rfl⟩

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

theorem Reached.more (r : Reached o s) (run : Run s e t) : Reached o t :=
  Stable.trans r run.stable

theorem Reached.code (r : Reached o s) (a : LoopResources o) : TextImage riscvInstructions o.pc s :=
  a.code.advance r

theorem Reached.grants (r : Reached o s) (a : LoopResources o) : CodeGrants riscvInstructions o.pc s := by
  have ex := (allPerm_true_iff _ _ _ _).mp (r.code a).executable
  exact ⟨a.aligned,(allPerm_true_iff _ _ _ _).mpr (fun i hi => ex i (by omega))⟩

theorem Public.positions (same : Public o b) (l : Position o i off s) (r : Position b i off t) :
    s.pc = t.pc := by rw [l.pc,r.pc,same.pc]

def parseBound := 3 + BlsG2Uncompress.RISCV64.instructionBound + 1
def sumBound := 4 + BlsG2Add.RISCV64.traceBound + 6
def roundBound := parseBound + sumBound

theorem parsed_pair (same : Public o b) (a : LoopResources o) (d : LoopResources b)
    (rs : Reached o s) (rt : Reached b t)
    (l : RoundReady o i (k::tail) p s) (r : RoundReady b i (k::tail) p t) :
    ∃ e x y, Run s e (tested x) ∧ Run t e (tested y) ∧
      e.length ≤ parseBound ∧ Decompressed o i k p x ∧ Decompressed b i k p y := by
  have pa : Run s (parseTrace s) (parseEntry s) := .scalar (rs.code a) wrapper_sail_image
    (parse_path o.pc s l.position.pc (rs.code a).loaded (rs.grants a))
  have pb : Run t (parseTrace t) (parseEntry t) := .scalar (rt.code d) wrapper_sail_image
    (parse_path b.pc t r.position.pc (rt.code d).loaded (rt.grants d))
  have ha := l.parse a.placed
  have hb := r.parse d.placed
  have ca : (header o).Cursor o.mem i k tail := ⟨l.suffix⟩
  have cb : (header b).Cursor b.mem i k tail := ⟨r.suffix⟩
  obtain ⟨left,ea⟩ := a.parse (rs.more pa) ca.inside ha
  have other : ∃ c : BlsG2Uncompress.RISCV64.Invocation (Child.parse.receiver o.pc), c.cpu = parseEntry t := by
    rw [same.pc];exact d.parse (rt.more pb) cb.inside hb
  obtain ⟨right,eb⟩ := other
  rw [← ea] at ha pa
  rw [← eb] at hb pb
  obtain ⟨e,x,y,n,ax,bx,hx,hy⟩ := parse_children (a := left) (d := right) a.placed d.placed
    same.pc a.aligned same.stack same.layout ha hb
  have rx := rs.more (pa.append ax)
  have ry := rt.more (pb.append bx)
  have ga : Run x (observations gate x) (tested x) := .scalar (rx.code a) wrapper_sail_image
    (gate_path o.pc x hx.position.pc (rx.code a).loaded (rx.grants a))
  have gb : Run y (observations gate y) (tested y) := .scalar (ry.code d) wrapper_sail_image
    (gate_path b.pc y hy.position.pc (ry.code d).loaded (ry.grants d))
  obtain ⟨args,len⟩ := parse_public s t (same.positions l.position r.position)
  have gates := gate_events x y (same.positions hx.position hy.position)
  rw [← args] at pb
  rw [← gates] at gb
  refine ⟨_,x,y,(pa.append ax).append ga,(pb.append bx).append gb,?_,hx,hy⟩
  rw [List.length_append,List.length_append,len,observations_length,gate_bytes]
  exact Nat.add_le_add_right (Nat.add_le_add_left n _) 1

#print axioms Reached.more
#print axioms Reached.code
#print axioms Reached.grants
#print axioms Public.positions
#print axioms parsed_pair

end Crypto.BlsAggregate.RISCV64
