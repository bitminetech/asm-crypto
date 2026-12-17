import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Answer
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMBody
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFront
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image} {f g : Record} {fp : BitVec 32}

def outputBytes (b : Buffers) (u : State) := toLE 32 (readLimbs u.mem b.challenge).value

structure Value (s u : State) (b : Buffers) (q : Request) : Prop where
  exactResult : reference b.scratch.bytes q =
    (statusWord u,if statusWord u = 0 then some (outputBytes b u) else none)
  unchanged : statusWord u ≠ 0 → Same s.mem u.mem b.output

theorem Value.failure (res : reference b.scratch.bytes q = (statusWord u,none))
    (kept : Same s.mem u.mem b.output) : Value s u b q := by
  have h := (reference_status b.scratch.bytes q).1
  rw [res] at h
  have bad : statusWord u ≠ 0 := fun eq => Bool.noConfusion (h.mp eq)
  exact ⟨by rw [if_neg bad,res],fun _ => kept⟩

theorem Value.success (res : reference b.scratch.bytes q = (statusWord u,some (outputBytes b u))) :
    Value s u b q := by
  have h := (reference_status b.scratch.bytes q).1
  rw [res] at h
  have ok : statusWord u = 0 := h.mpr rfl
  exact ⟨by rw [if_pos ok,res],fun bad => (bad ok).elim⟩

theorem Value.sufficient (h : Value s u b q) (fit : required q ≤ b.scratch.bytes) :
    statusWord u ≠ 1 := by
  have status := (reference_status b.scratch.bytes q).2
  rw [h.exactResult] at status
  exact fun small => (Nat.not_lt.mpr fit) (status.mp small)

theorem outputBytes.same (kept : Same s.mem u.mem b.output) (valid : b.output.Valid) :
    outputBytes b u = outputBytes b s := by
  have low := kept.first valid (by change 8 ≤ 32;decide)
  have word (i : Nat) (hi : i + 8 ≤ 32) := kept.word valid i hi
  change u.mem.read64 b.challenge = s.mem.read64 b.challenge at low
  simp only [Buffers.output] at word
  unfold outputBytes readLimbs
  rw [low,word 8 (by decide),word 16 (by decide),word 24 (by decide)]

theorem Response.value (h : Response b q s u site)
    (kept : Same v.mem s.mem b.output)
    (unchanged : Same u.mem w.mem b.output)
    (valid : b.output.Valid) (status : statusWord w = site.status (statusWord u)) :
    Value v w b q := by
  cases h with
  | failure res intact =>
    exact Value.failure (by rw [status,res]) (kept.trans (intact.trans unchanged))
  | output res =>
    apply Value.success
    rw [status,outputBytes.same unchanged valid]
    exact res

structure Result (image : Crypto.Kzg.CellChallenge.ARM64.Image) (s u : State) (b : Buffers) (q : Request)
    (fixed : Region → Prop) : Prop extends Value s u b q where
  sufficient : required q ≤ b.scratch.bytes → statusWord u ≠ 1
  returned : u.pc = s.readReg64 .lr
  stackRestored : u.sp = s.sp
  live : u.status = .Running
  platform : Anchor image s u
  preserved : ∀ i : Fin 12, u.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  frame : ∀ p, (ownership b (stack s) fixed).protected p →
    ¬(ownership b (stack s) fixed).exclusive p → u.mem.cells p = s.mem.cells p

theorem Result.of_carried (carried : Carried b (stack s) fixed s u) (value : Value s u b q)
    (back : u.pc = s.readReg64 .lr) (sp : u.sp = s.sp)
    (live : u.status = .Running)
    (platform : Anchor image s u) (preserved : ∀ i : Fin 12, u.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    Result image s u b q fixed :=
  ⟨value,value.sufficient,back,sp,live,platform,preserved,fun p hit away =>
    carried.shared p (hit.resolve_right away)⟩

#print axioms Response.value
#print axioms Result.of_carried
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
