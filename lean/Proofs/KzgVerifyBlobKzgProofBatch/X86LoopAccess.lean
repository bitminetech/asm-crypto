import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopState
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Crypto.Kzg.BatchImages.X86_64 (rd)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses localAccesses)
open Crypto.X86_64 (DataByte dataAccesses operandAccess)
open Crypto.Kzg.CellChallenge.X86_64 (observes)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.ChaCha20.X86_64 (fromReg)

variable {s : Cpu} {a : Authority} {base : Val} {adx : Bool} {p : Placement}

def Counter (a : Authority) (s : Cpu) :=
  ∀ q, DataByte (rd (addr s)) q → canonical q = true ∧ a.readable q ∧ a.writable q

private theorem extent (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    1390 ≤ Crypto.Keccak256.byteLength (Calls.bytes adx p) := by
  have all : (Calls.profiles adx).all (fun q =>
      decide (1390 ≤ Crypto.Keccak256.byteLength (Calls.bytes adx q))) = true := by
    cases adx <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all _ profile)

private theorem text {i : Instr} {off : Nat} {data}
    (profile : p ∈ Calls.profiles adx)
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base a)
    (pc : s.rip = base + BitVec.ofNat 64 off) (len : off + i.len ≤ 1390)
    (ok : ∀ d ∈ data, ∀ q, DataByte d q → canonical q = true ∧
      if d.write then a.writable q else a.readable q) :
    PermittedAccesses a s i data := by
  refine ⟨?_,ok⟩
  rintro _ ⟨j,inside,rfl⟩
  change j < i.len at inside
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  exact entry.code _ (lt_of_lt_of_le (by omega) (extent adx profile))

theorem ready_guard (l : Loop) (profile : p ∈ Calls.profiles adx)
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base a)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).offset)
    (live : s.ms = none) (data : Counter a s) : Ready a s (test l) := by
  refine ⟨live,⟨[rd (addr s)],?_,text profile entry pc (by cases l <;> decide) ?_⟩,?_⟩
  · simp [observes,loadWord,localAccesses,dataAccesses,operandAccess,rd,addr,Ea.addr,Ea.offset,fromReg,
      Size.bytes,BitVec.add_comm]
  · intro d hd q hit
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨(data q hit).1,(data q hit).2.1⟩
  · rw [load_word_effect _ _ _ _ _ live]
    refine ⟨live,⟨[],rfl,text (off := (x86Site l).offset+5) profile entry ?_
      (by cases l <;> decide) (by simp)⟩,?_⟩
    · change s.rip + _ = _
      rw [pc,BitVec.add_assoc,BitVec.ofNat_add]
    · rw [step_cmp_reg_reg _ _ _ (by exact live)]
      refine ⟨live,⟨[],rfl,text (off := (x86Site l).offset+8) profile entry ?_
        (by cases l <;> decide) (by simp)⟩,trivial⟩
      change s.rip + _ + _ = _
      rw [pc,BitVec.add_assoc,BitVec.add_assoc,BitVec.ofNat_add]
      rfl

theorem ready_back (l : Loop) (profile : p ∈ Calls.profiles adx)
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base a)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Site l).backOffset)
    (live : s.ms = none) (data : Counter a s) : Ready a s (back l) := by
  refine ⟨live,⟨[rd (addr s),⟨true,addr s,8⟩],?_,text profile entry pc (by cases l <;> decide) ?_⟩,?_⟩
  · simp [observes,inc,localAccesses,dataAccesses,operandAccess,rd,addr,Ea.addr,Ea.offset,fromReg,
      Size.bytes,BitVec.add_comm]
  · intro d hd q hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact ⟨(data q hit).1,(data q hit).2.1⟩
    · exact ⟨(data q hit).1,(data q hit).2.2⟩
  · rw [increased s live]
    refine ⟨live,⟨[],rfl,text (off := (x86Site l).backOffset+6) profile entry ?_
      (by cases l <;> decide) (by simp)⟩,trivial⟩
    change s.rip + _ = _
    rw [pc,BitVec.add_assoc,BitVec.ofNat_add]

#print axioms ready_guard
#print axioms ready_back
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
