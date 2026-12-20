import Proofs.KzgVerifyBlobKzgProofBatch.X86TransferSetup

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
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)


def front (c : Piece) (s : Cpu) : Events :=
  eventsFor (selectOps c) s

structure Start (ctx : Context) (c : Piece) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  pc : s.rip = ctx.base + BitVec.ofNat 64 (start c)
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  code : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  live : s.ms = none
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s (selectOps c)

variable {ctx : Context} {c : Piece} {s t : Cpu}

theorem Start.run (h : Start ctx c s) :
    Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s (front c s) (selected c s) := by
  obtain ⟨_,path,_,obs⟩ := Block.replay_sequence (selected_code c ctx.adx h.profile) h.pc h.code h.image h.ready
  rw [obs] at path
  exact path

theorem Start.trace (h : Start ctx c s) (g : Start ctx c t)
    (_stack : PointArgs.sp s = PointArgs.sp t) : front c s = front c t := by
  have pc := h.pc.trans g.pc.symm
  cases c <;> simp only [front,selectOps,eventsFor,leaWord,fromReg]
  all_goals simp (disch := first | exact h.live | exact g.live | rfl) only [step_lea]
  all_goals simp (config := {decide := true}) [Crypto.Kzg.CellChallenge.X86_64.observes,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,pc]

theorem front_length (c : Piece) (s : Cpu) : (front c s).length ≤ 6 := by
  cases c
  · change 3 ≤ 6;decide
  · change 2 ≤ 6;decide
  · change 2 ≤ 6;decide
  · change 3 ≤ 6;decide
  · change 2 ≤ 6;decide

structure Site (ctx : Context) (c : Piece) (s : Cpu) where
  first : Start ctx c s
  mid : Cpu
  cpu : mid = selected c s
  copy : Accesses ctx c mid

theorem Site.state (h : Site ctx c s) :
    h.mid.regs.get .rcx = origin ctx.base s c ∧ h.mid.regs.get .rdx = destAddr s c ∧
    PointArgs.sp h.mid = PointArgs.sp s ∧ h.mid.mem = s.mem := by
  rw [h.cpu]
  obtain ⟨x,y,_,sp,m,_⟩ := effect c s ctx.base h.first.pc h.first.live
  exact ⟨x,y,sp,m⟩

def Site.out (h : Site ctx c s) := block (chunk c) h.mid
def Site.trace (h : Site ctx c s) := front c s ++ log c h.mid

theorem Site.same (h : Site ctx c s) (g : Site ctx c t) (stack : PointArgs.sp s = PointArgs.sp t)
    (a : origin ctx.base s c = origin ctx.base t c) (b : destAddr s c = destAddr t c) :
    h.trace = g.trace := by
  obtain ⟨l,r,sp,_⟩ := h.state
  obtain ⟨l',r',sp',_⟩ := g.state
  rw [trace,trace,h.first.trace g.first stack,h.copy.trace g.copy (sp.trans (stack.trans sp'.symm))
    (l.trans (a.trans l'.symm)) (r.trans (b.trans r'.symm))]

theorem Site.result (h : Site ctx c s) :
    h.out.rip = ctx.base + BitVec.ofNat 64 (stop c) ∧ PointArgs.sp h.out = PointArgs.sp s ∧
    (byteView h.out.mem) = copyWords (byteView s.mem) (destAddr s c) (origin ctx.base s c) (chunk c).words ∧
    h.trace.length ≤ 150 := by
  have done := h.copy.run.2
  obtain ⟨l,r,sp,m⟩ := h.state
  refine ⟨?_,done.stack.trans sp,?_,?_⟩
  · unfold out
    rw [done.pc,h.copy.pc,BitVec.add_assoc,← BitVec.ofNat_add,advance]
  · unfold out
    rw [done.mem,l,r,m]
  · rw [trace,List.length_append]
    exact Nat.add_le_add (front_length _ _) (length _ _)

#print axioms Start.run
#print axioms Start.trace
#print axioms front_length
#print axioms Site.state
#print axioms Site.same
#print axioms Site.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
