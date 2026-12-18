import Proofs.BlsExpandMessageXmd.ARMTrace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

open Crypto.Baseline hiding Address
open Crypto.BlsXmd.ARM64 (Context Plan Part Input Stack Saved Plain ProfileABI ReadyCode Code
  Access Writes Same Holds Enter WorkerPost WorkerTrace WorkerPublic Return Schedule
  lengthRegion domainRegion programRegion vector_registers hashText Window)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents frameReturnEvents restoreState savedRegister
  writeWords_canRead writeWords_word)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Mul.ARM64 (code_view)
open Crypto.HMACSHA256 (stackRegion EncodedByteList BorrowedNative)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
open Crypto.Kzg.FrPow.ARM64 (modelStep modelEnvironment)
local notation "Machine" => Crypto.ARM64.CallFrame.State

variable {c : Context} {s t u : State} {log : List InstructionObservation}

open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm)
open Crypto.BlsXmd.ARM64 (encoded_real)

theorem owned_cell {q : Address} (owned : c.sc.exclusive q) (s : State) :
    (c.cpu s).mem.cells q = s.mem.cells q := by
  have held : c.sc.protected q := .inr owned
  change (restrictMem c.sc s.mem).cells q = _
  unfold restrictMem
  cases eq : s.mem.cells q with
  | none => simp [eq]
  | some pair =>
    obtain ⟨perm,byte⟩ := pair
    cases perm <;> simp [eq,restrictPerm,held,owned]

theorem real_frame {r : Region} (owns : ∀ q, r.Contains q → c.sc.exclusive q)
    (same : Same (c.cpu s).mem (c.cpu t).mem r)
    (mem : SameCellsOn c.sc.protected t.mem u.mem) : Same s.mem u.mem r := by
  intro q h
  have grant := owns q h
  rw [← mem q (.inr grant),← owned_cell grant t,same q h,owned_cell grant s]

def Request.reference (r : Request c s) :=
  result r.message.value.bytes r.tag.value.bytes (len s).toNat r.scratch.extent r.uniform.extent

theorem Request.status (r : Request c s) : (route s).code = r.reference.1 := by
  rw [route_code,msg,dst,work,outSize,r.message.count,r.tag.count,r.scratch.size,r.uniform.size]
  rfl

theorem Request.success (r : Request c s) (ok : route s = .expand) :
    r.reference = (0,some r.output.bytes) ∧ r.output.WellFormed := by
  obtain ⟨lenOK,scratchOK,capacity⟩ := r.enough.mp ok
  exact ⟨BlsXmd.success _ _ _ _ _ lenOK scratchOK capacity,output_valid capacity⟩

theorem Request.failure (r : Request c s) (no : route s ≠ .expand) :
    r.reference.1 ≠ 0 ∧ r.reference.2 = none := by
  have code : r.reference.1 ≠ 0 := by
    rw [← r.status]
    generalize route s = x at no ⊢
    cases x <;> first | contradiction | decide
  exact ⟨code,if_neg code⟩

structure Result (r : Request c (c.cpu s)) (out : State) : Prop extends Return c s out r.reference.1 where
  value : match r.reference.2 with
    | some bytes =>
      let v : ByteList := ⟨r.uniform.extent,24,bytes⟩
      v.WellFormed ∧ EncodedByteList out.mem r.uniform.region.base v
    | none => Same s.mem out.mem r.uniform.region ∧ Same s.mem out.mem r.scratch.region
  enough : (len (c.cpu s)).toNat ≤ maxLength →
    required r.message.value.bytes.size r.tag.value.bytes.size ≤ r.scratch.extent →
    24+(len (c.cpu s)).toNat ≤ r.uniform.extent → out.readReg64 .x0 = 0

theorem Post.transport {r : Request c (c.cpu s)} (post : Post r (c.cpu t))
    (path : c.Path s log t) (reg : CPUProjection t = CPUProjection u)
    (mem : SameCellsOn c.sc.protected t.mem u.mem) : Result r u := by
  have a := post.abi
  have ret : Return c s u r.reference.1 := path.result reg mem (post.status.trans r.status)
    post.returned post.live ⟨a.nonvolatile,a.stack,a.vectors,a.scalar,a.fpsr,a.threadPointer⟩
  refine ⟨ret,?_,?_⟩
  · by_cases ok : route (c.cpu s) = .expand
    · obtain ⟨ref,valid⟩ := r.success ok
      rw [ref]
      have enc := encoded_real (s := t) (c := c) (post.good ok)
      exact ⟨valid,enc.preserved valid (Nat.le_refl r.uniform.extent) r.uniform.valid
        (fun q h => (mem q (.inr (r.uniform.held q h))).symm)⟩
    · rw [(r.failure ok).2]
      obtain ⟨out,work⟩ := post.failed ok
      exact ⟨real_frame r.uniform.held out mem,real_frame r.scratch.held work mem⟩
  · intro lenOK workOK outOK
    have ok := r.enough.mpr ⟨lenOK,workOK,outOK⟩
    rw [ret.status,(r.success ok).1]

#print axioms owned_cell
#print axioms real_frame
#print axioms Request.status
#print axioms Request.success
#print axioms Request.failure
#print axioms Post.transport

end Crypto.BlsExpandMessageXmd.ARM64
