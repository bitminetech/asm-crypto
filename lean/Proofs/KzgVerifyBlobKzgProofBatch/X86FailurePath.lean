import Proofs.KzgVerifyBlobKzgProofBatch.X86Placed
import Proofs.KzgVerifyBlobKzgProofBatch.X86RejectTrace

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

private theorem steps (k : Check) (s : Cpu) :
    eventsFor (test k) s = observations (test k) s ∧
    eventsFor (exitOps k) s = observations (exitOps k) s := by
  cases k <;> exact ⟨rfl,rfl⟩

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
private theorem size_bound (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    430 ≤ Crypto.Keccak256.byteLength (Calls.bytes adx p) := by
  have all : (Calls.profiles adx).all (fun q =>
      decide (430 ≤ Crypto.Keccak256.byteLength (Calls.bytes adx q))) = true := by
    cases adx <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p profile)

private theorem empty {i : Instr} {s : Cpu} {base : Val} {image : List (Array UInt8)}
    {rights : Authority} {off : Nat}
    (entry : Crypto.X86_64.Linked.CodeAuthority image base rights)
    (pc : s.rip = base + BitVec.ofNat 64 off) (len : off + i.len ≤ Crypto.Keccak256.byteLength image) :
    Crypto.HMACSHA256.X86_64.PermittedAccesses rights s i [] := by
  refine ⟨?_,by simp⟩
  rintro _ ⟨j,inside,rfl⟩
  change j < i.len at inside
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  exact entry.code _ (by omega)

theorem ready_test {p : Placement} (adx : Bool) (profile : p ∈ Calls.profiles adx)
    (k : Check) {s : Cpu} {base : Val} {rights : Authority}
    (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base rights)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Failure k).pc)
    (live : s.ms = none) : Ready rights s (test k) := by
  have extent := size_bound adx profile
  cases k <;> refine ⟨live,⟨[],rfl,empty entry pc (Nat.le_trans (by decide) extent)⟩,
    ?_,⟨[],rfl,?_⟩,trivial⟩
  all_goals first | rw [parse_test _ live] | rw [low_effect _ live]
  all_goals first | exact live | skip
  · refine empty (off := 246) entry ?_ (Nat.le_trans (by decide) extent)
    simp only [parseTested,pc,BitVec.add_assoc]
    rfl
  · refine empty (off := 281) entry ?_ (Nat.le_trans (by decide) extent)
    simp only [lowResult,Cpu.setRip,pc,BitVec.add_assoc]
    rfl
  · refine empty (off := 421) entry ?_ (Nat.le_trans (by decide) extent)
    simp only [parseTested,pc,BitVec.add_assoc]
    rfl

theorem rejected_placed {p : Placement} {k : Check} {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (adx : Bool) (profile : p ∈ Calls.profiles adx) (base : Val) (rights : Authority) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (x86Failure k).pc)
    (image : loaded (Calls.bytes adx p) base s) (entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base rights)
    (live : s.ms = none) (raw : s.regs.get .rax = k.raw)
    (grants : Ready rights (tested k s) (exitOps k))
    (target : canonical (s.rip + (x86Failure k).delta) = true)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64)) = true) :
    let t := out k s
    LinkedReplay (Block.family (Calls.bytes adx p) base) rights s
      (observations (test k) s ++ observations (exitOps k) (tested k s)) t ∧
    reference v = (t.regs.get .rax,none) ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp + 104#64 + 56#64 ∧
    t.rip = s.mem.readSize .q (s.regs.get .rsp + 104#64 + 48#64) ∧ t.mem = s.mem ∧
    ∀ j : Fin 6, t.regs.get (Crypto.X86_64.savedReg j) =
      s.mem.readSize .q (s.regs.get .rsp + 104#64 + BitVec.ofNat 64 (8 * (5 - j.val))) := by
  let u := tested k s
  let w := execute (report k) u
  have atExit : u.rip = base + BitVec.ofNat 64 (x86Failure k).fail := by
    simp only [u,tested,raw,if_neg k.nonzero.1,pc,BitVec.add_assoc]
    cases k <;> rfl
  have ok : u.ms = none := by cases k <;> exact live
  have ready := ready_test adx profile k entry pc live
  have path : X86.run (test k) s = tested k s := gate k s live target (.inr raw)
  obtain ⟨_,first,_,obs⟩ := Block.replay_sequence (placed adx k profile).1 pc entry image ready
  rw [obs,(steps k s).1,path] at first
  obtain ⟨value,alive,mem,sp,df⟩ := reported k u (by cases k <;> exact raw) ok
  have same : w.mem = s.mem := mem.trans (by cases k <;> rfl)
  have stack : w.regs.get .rsp = s.regs.get .rsp := sp.trans (by cases k <;> rfl)
  have dir : w.flags.df = s.flags.df := df.trans (by cases k <;> rfl)
  have endRun := leave_effect .blob w alive (by rw [same,stack]; exact ret)
  have eq : out k s = execute (leave .blob) w := by
    unfold out exitOps
    rw [execute_append]
  rw [same,stack,dir,show w.regs.get .rax = k.code from value] at endRun
  obtain ⟨_,last,_,obs⟩ := Block.replay_sequence (placed adx k profile).2 atExit entry
    (first.keeps_code entry image) grants
  rw [obs,(steps k u).2] at last
  dsimp only
  refine ⟨first.append last,?_⟩
  rw [eq,endRun.1]
  exact ⟨fail.answer,endRun.2⟩


#print axioms rejected_placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reject
