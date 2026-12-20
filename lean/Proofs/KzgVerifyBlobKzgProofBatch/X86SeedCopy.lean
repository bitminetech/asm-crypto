import Proofs.KzgVerifyBlobKzgProofBatch.WeightSeed
import Proofs.KzgVerifyBlobKzgProofBatch.X86SeedOps

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Weights (cell Literal Write usable)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open EthLib.Cryptography.Bls (Fr)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copies_one_effect insertedLiteral)
open Crypto.Kzg.FrPow.X86_64 (initialized_words inserted_regs inserted_pc inserted_live)
open Crypto.X86_64 (byteView_write64)

def out (s : Cpu) := execute ops s

structure Start (ctx : Context) (r : Region) (n : Nat) (s : Cpu) : Prop where
  profile : ctx.profile ∈ Calls.profiles ctx.adx
  pc : s.rip = ctx.base + 709#64
  live : s.ms = none
  image : Crypto.X86_64.FieldReplay.loaded (Calls.bytes ctx.adx ctx.profile) ctx.base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes ctx.adx ctx.profile) ctx.base ctx.auth
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s ops
  dest : s.mem.readSize .q (s.regs.get .rsp + 32#64) = (cell r n 0 false).base
  pool : Literal (byteView s.mem) (literal ctx.base) r
  valid : (⟨s.regs.get .rsp + 80#64,8⟩ : Region).Valid
  away : (⟨s.regs.get .rsp + 80#64,8⟩ : Region).Disjoint r

variable {ctx : Context} {r : Region} {n cap : Nat} {s t : Cpu}

theorem Start.effect (h : Start ctx r n s) (ready : Ready r cap n) (pos : 0 < n) :
    (out s).rip = ctx.base + 763#64 ∧ PointArgs.sp (out s) = PointArgs.sp s ∧ (out s).ms = none ∧
    Write r n 0 false (byteView s.mem) (byteView (out s).mem) Fr.one := by
  let u := execute selectOps s
  let v := insertedLiteral u
  obtain ⟨a,b,pc,mem,sp,live⟩ := selected s _ h.pc h.live
  rw [h.dest] at b
  have store := initialized_words u (by unfold u;rw [a];exact h.pool.valid)
    (by unfold u;rw [b];exact (usable ready pos false).valid)
    (by unfold u;rw [a,b];exact h.pool.free ready pos)
  have finish : out s = execute reset v := by
    rw [out,ops,execute_append,execute_append,copies_one_effect _ live]
  have stack : v.regs.get .rsp = s.regs.get .rsp := (inserted_regs u .rsp (by decide)).trans sp
  obtain ⟨ram,regs,last,ok⟩ := reset_effect v ((inserted_live u).trans live)
  rw [finish]
  refine ⟨?_,?_,ok,?_⟩
  · rw [last,show v.rip = _ from inserted_pc u,show u.rip = _ from pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · change (execute reset v).regs.get .rsp = _
    rw [regs];exact stack
  · unfold u at store
    rw [a,b,mem] at store
    apply h.pool.copy ready pos store
    intro q hit
    rw [ram,stack,byteView_write64]
    exact BlsPairingCheck.outside_store _ _ h.valid q (fun bad => h.away q ⟨bad,hit⟩)

#print axioms Start.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Seed
