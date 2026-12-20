import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTransferSetup

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.Kzg.VerifyImpl.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)

open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


def front (c : Piece) (s : CPU) : Events :=
  Crypto.AES128CTR.RISCV64.observations ((selectOps c).map core) s

structure Start (ctx : Context) (c : Piece) (s : CPU) : Prop where
  profile : ctx.profile ∈ riscvShaCalls
  pc : s.pc = ctx.base + BitVec.ofNat 64 (start c)
  image : Placed.Installed ctx.profile ctx.base s
  code : Crypto.Poly1305.RISCV64.CodeGrants (Calls.bytes ctx.profile) ctx.base s
  data : Crypto.AES128CTR.RISCV64.DataGrants ((selectOps c).map core) s

variable {ctx : Context} {c : Piece} {s t : CPU}

theorem Start.run (h : Start ctx c s) :
    PointArgs.Path ctx.profile ctx.base s (front c s) (selected c s) := by
  have path := Placed.fragment_replay (selected_code c h.profile) h.pc h.image h.code h.data
  rw [Crypto.AES128CTR.RISCV64.run_core] at path
  exact path

theorem Start.trace (h : Start ctx c s) (g : Start ctx c t)
    (_stack : s.reg 2 = t.reg 2) : front c s = front c t := by
  have pc := h.pc.trans g.pc.symm
  cases c <;> simp (config := {decide := true}) [front,selectOps,Crypto.AES128CTR.RISCV64.observations,
    Crypto.AES128CTR.RISCV64.Op.accesses,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,add,ins,lift,li,mov,
    Instruction.step,CPU.advance,CPU.put,pc]

theorem front_length (c : Piece) (s : CPU) : (front c s).length ≤ 6 := by
  cases c
  · change 5 ≤ 6;decide
  · change 5 ≤ 6;decide
  · change 6 ≤ 6;decide
  · change 5 ≤ 6;decide
  · change 5 ≤ 6;decide

structure Site (ctx : Context) (c : Piece) (s : CPU) where
  first : Start ctx c s
  mid : CPU
  cpu : mid = selected c s
  copy : Accesses ctx c mid

theorem Site.state (h : Site ctx c s) :
    h.mid.reg 29#5 = origin ctx.base s c ∧ h.mid.reg 30#5 = destAddr s c ∧
    h.mid.reg 2 = s.reg 2 ∧ h.mid.mem = s.mem := by
  rw [h.cpu]
  obtain ⟨x,y,_,_,sp,m⟩ := effect c s ctx.base h.first.pc
  exact ⟨x,y,sp,m⟩

def Site.out (h : Site ctx c s) := block (chunk c) h.mid
def Site.trace (h : Site ctx c s) := front c s ++ log c h.mid

theorem Site.same (h : Site ctx c s) (g : Site ctx c t) (stack : s.reg 2 = t.reg 2)
    (a : origin ctx.base s c = origin ctx.base t c) (b : destAddr s c = destAddr t c) :
    h.trace = g.trace := by
  obtain ⟨l,r,sp,_⟩ := h.state
  obtain ⟨l',r',sp',_⟩ := g.state
  rw [trace,trace,h.first.trace g.first stack,h.copy.trace g.copy (sp.trans (stack.trans sp'.symm))
    (l.trans (a.trans l'.symm)) (r.trans (b.trans r'.symm))]

theorem Site.result (h : Site ctx c s) :
    h.out.pc = ctx.base + BitVec.ofNat 64 (stop c) ∧ h.out.reg 2 = s.reg 2 ∧
    h.out.mem = copyWords s.mem (destAddr s c) (origin ctx.base s c) (chunk c).words ∧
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
