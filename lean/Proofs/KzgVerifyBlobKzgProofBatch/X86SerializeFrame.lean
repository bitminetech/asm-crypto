import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptStart
import Proofs.KzgVerifyBlobKzgProofBatch.CallerBorrow

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (add_step shift plus)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Poly1305.X86_64 (load_word_effect)


theorem preserves (y : Bool) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Preserves s (launch y p base s) := by
  simp only [launch,Calls.entered,execute,ops,plus,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,scale_step _ .rdi _ (by exact live) (by decide),
    add_step _ .rdi _ _ (by exact live) rfl,load_word_effect _ _ _ _ _ (by exact live),
    add_step _ .rsi _ _ (by exact live) rfl]
  constructor <;> rfl

#print axioms preserves
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.BlsMillerLoop (Stack)
open Crypto.Kzg.FrToBytes.X86_64 (ownedStack)
open X86
open Crypto.X86_64 (byteView)
open EncodeArgs (launch)
variable {ctx : Context} {l : BlobRow} {y : Bool} {s t u : Cpu} {time : Nat} {args body : Events}
  {caller : Caller.Layout} {v : Input} {k : Stack}

theorem Leg.preserves (leg : Leg ctx l y s time args body u) : Preserves s u := by
  obtain ⟨_,c,valid,walk⟩ := leg
  exact (EncodeArgs.preserves y ctx.profile ctx.base s c.start.live).trans
    (Preserves.saved walk.callRun.result.saved)

theorem Leg.kept (leg : Leg ctx l y s time args body u)
    (q : Address) (guard : ctx.parent.protected q)
    (away : ¬(Crypto.HMACSHA256.stackRegion (PointArgs.sp s - 8#64) 232).Contains q)
    (slot : ¬(⟨PointArgs.sp s - 8#64,8⟩ : Region).Contains q)
    (miss : ¬(Transcript.scalar l.scratch l.count l.index y).Contains q) :
    (Crypto.X86_64.byteView u.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  obtain ⟨_,c,valid,walk⟩ := leg
  obtain ⟨_,_,_,_,_,stack,ram,_⟩ := c.start.enter
  have out := c.start.regions.2
  rw [← out] at miss
  rw [← stack] at away
  have safe := c.start.safe
  have init := BlsPairingCheck.outside_store (byteView s.mem) (Serializer.link ctx.base y) safe q slot
  refine Eq.trans ?_ init
  rw [← Crypto.X86_64.byteView_write64,← ram]
  apply Crypto.BlsKeyValidatePoint.X86_64.byteView_cells
  exact walk.callRun.kept q guard (fun hit => hit.elim away miss)

theorem Leg.effect (leg : Leg ctx l y s time args body u)
    (space : Caller.Space caller v k) (held : Caller.Borrow ctx.parent caller v k)
    (scratch : l.scratch = caller.scratch v) (fits : 232 ≤ k.depth)
    (stack : s.regs.get .rsp - 8#64 = k.child) (len : k.link = 8) :
    Caller.Scheduled ctx.parent caller v k (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  have valid : l.Valid := by obtain ⟨_,_,v,_⟩ := leg; exact v
  have area := (Transcript.scalar_usable valid.ready valid.range y).1
  rw [scratch] at area
  apply space.scheduled held fits area
  intro q guard away _slot miss
  apply leg.kept q guard
  · unfold PointArgs.sp
    rw [stack]
    exact away
  · unfold PointArgs.sp
    rw [stack]
    unfold Crypto.BlsMillerLoop.Stack.returnSlot at _slot
    rw [len] at _slot
    exact _slot
  · unfold Transcript.scalar
    rw [scratch]
    exact miss

#print axioms Leg.preserves
#print axioms Leg.kept
#print axioms Leg.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
