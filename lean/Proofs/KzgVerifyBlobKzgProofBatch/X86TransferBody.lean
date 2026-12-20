import Proofs.KzgVerifyBlobKzgProofBatch.X86TransferCode

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)

open X86
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)
open Crypto.BlsG1Uncompress.X86_64 (wrapperFamily)
open Crypto.X86_64.FieldReplay (loaded Replay)
open Crypto.X86_64.Linked (LinkedReplay Family)
open Crypto.BlsG1Mul.Standard.X86_64 (copy_one_grants parentTrace)
open Crypto.BlsSkToPk.X86_64 (xy_permissions)
open Crypto.BlsG1Neg.X86_64 (copySequence)
open private plain_replay plain_checked from Proofs.KzgVerifyImpl.X86CopyReplay

def family (ctx : Context) : Family Unit :=
  { wrapperFamily ctx.base with bytes := fun _ => Calls.bytes ctx.adx ctx.profile, decoder := fun _ => Crypto.Kzg.BatchImages.X86_64.decodeChunk }

def log (c : Piece) (s : Cpu) := parentTrace (chunk c).ops s

structure Accesses (ctx : Context) (c : Piece) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  pc : s.rip = ctx.base + BitVec.ofNat 64 (body c)
  image : loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  code : CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  copy : CopyReady (chunk c) ctx.auth s

variable {ctx : Context} {c : Piece} {s t : Cpu}

theorem toFamily {ops : List Instr} {events : Events}
    (path : Replay Crypto.Kzg.BatchImages.X86_64.decodeChunk (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth s ops events t) :
    LinkedReplay (family ctx) ctx.auth s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := family ctx) (r := ()) live fetched (.localInstruction form) observed grants ih

theorem replay {piece : Piece} {a : Authority} {c : Chunk} (h : CopyReady c a s)
    (pc : s.rip = ctx.base + BitVec.ofNat 64 (body piece))
    (image : loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s)
    (code : CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base a)
    (check : checkFragmentIn (Calls.bytes ctx.adx ctx.profile) (body piece) c.ops = true) :
    Replay Crypto.Kzg.BatchImages.X86_64.decodeChunk (Calls.bytes ctx.adx ctx.profile) ctx.base a s c.ops (parentTrace c.ops s)
      (block c s) := by
  have grants : Crypto.Poly1305.X86_64.DataGrants a c.ops s := by
    cases c
    · rw [words_code.1]
      exact (xy_permissions 18 s a h.live h.grants).1
    · rw [words_code.2.1]
      exact (xy_permissions 12 s a h.live h.grants).1
    · rw [words_code.2.2]
      exact copy_one_grants s a h.live h.source h.target h.apart
        (fun i => (h.grants i.val i.isLt).1) (fun i => (h.grants i.val i.isLt).2) 6 le_rfl
    · rw [show Chunk.h.ops = copySequence 24 from twist_code]
      exact (xy_permissions 24 s a h.live h.grants).1
    · rw [show Chunk.realH.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
      exact copy_one_grants s a h.live h.source h.target h.apart
        (fun i => (h.grants i.val i.isLt).1) (fun i => (h.grants i.val i.isLt).2) 6 le_rfl
    · rw [show Chunk.q.ops = copySequence 24 from twist_code]
      exact (xy_permissions 24 s a h.live h.grants).1
    · rw [show Chunk.realQ.ops = Crypto.BlsG1Mul.Standard.X86_64.copyOne 6 by rfl]
      exact copy_one_grants s a h.live h.source h.target h.apart
        (fun i => (h.grants i.val i.isLt).1) (fun i => (h.grants i.val i.isLt).2) 6 le_rfl
  obtain ⟨data,seen⟩ := plain_replay c.ops (plain_checked c) a s grants
  have done := block_effect c s h.live h.source h.target h.apart
  obtain ⟨_,path⟩ := wrapper_replay_image check pc image code data done.live
  rw [replay_observes path,seen] at path
  exact path

theorem Accesses.run (h : Accesses ctx c s) :
    LinkedReplay (family ctx) ctx.auth s (log c s) (block (chunk c) s) ∧
    Copied (chunk c) s (block (chunk c) s) :=
  ⟨toFamily (ctx := ctx) (replay (ctx := ctx) (piece := c) h.copy h.pc h.image h.code
    (linked c ctx.adx h.profile)), block_effect _ _ h.copy.live h.copy.source h.copy.target h.copy.apart⟩

theorem Accesses.trace (h : Accesses ctx c s) (g : Accesses ctx c t)
    (_stack : PointArgs.sp s = PointArgs.sp t)
    (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    log c s = log c t :=
  block_public _ h.copy g.copy (h.pc.trans g.pc.symm) src dst

theorem length (c : Piece) (s : Cpu) : (log c s).length ≤ 144 := by
  rw [log,Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length]
  cases c <;> decide

#print axioms toFamily
#print axioms replay
#print axioms Accesses.run
#print axioms Accesses.trace
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
