import Proofs.KzgEvaluate.RISCVHitCopy
import Proofs.KzgEvaluate.HitLayout
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

def hitEvents (s : CPU) := observations hitCopy s
def hitJumpAt : Nat := 122

theorem AtIndex.input (h : AtIndex c s i (scanChoice true)) :
    polyAddr s = (slot c.req.input i).base := by
  rw [polyAddr,h.indexEq,h.running.regs.poly,scaled]
  exact BitVec.add_comm _ _

structure Selected (c : Context) (s t : CPU) (i : Nat) (es : List (List Access)) : Prop where
  path : c.Path s es t
  result : residue (view t) c.req.result = residue (view s) (slot c.req.input i).base
  running : Running c t
  pc : t.pc = c.base + BitVec.ofNat 64 hitJumpAt

theorem select_checked (h : AtIndex c s i (scanChoice true)) (hi : i < 4096) :
    Selected c s (execute hitCopy s) i (hitEvents s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have arg := (l.inputs hi).2
  have ok := hit_effect s
  have path : c.Path s (hitEvents s) (execute hitCopy s) := by
    refine embed_main (fragment_replay (fragment _ _ _ fragments.hitCopyOK) h.pc a.main a.exec
      (hit_grants s ?_ ?_))
    · rw [h.input]
      exact a.readable arg
    · rw [r.regs.dest]
      have out : (request c.entry).result = c.req.dest.base := rfl
      rw [out]
      exact a.writable l.result.toBlock fun _ hp => .inr (.inr hp)
  have result : Stored c.req.dest (view s) (view (execute hitCopy s))
      (residue (view s) (slot c.req.input i).base) := by
    unfold view
    rw [ok.memory,h.input,r.regs.dest]
    exact stored_transfer (view s) (slot c.req.input i) c.req.dest arg.valid l.result.valid rfl rfl (l.hitApart hi)
  have active := r.active.output path result.frame
  have saved : Registers c.entry (execute hitCopy s) :=
    ⟨(ok.stable 2#5 (by decide) (by decide)).trans r.regs.stack,
      (ok.stable 9#5 (by decide) (by decide)).trans r.regs.dest,
      (ok.stable 19#5 (by decide) (by decide)).trans r.regs.point,
      (ok.stable 18#5 (by decide) (by decide)).trans r.regs.poly,
      (ok.stable 20#5 (by decide) (by decide)).trans r.regs.roots,
      (ok.stable 21#5 (by decide) (by decide)).trans r.regs.factors,
      (ok.stable 22#5 (by decide) (by decide)).trans r.regs.inverse⟩
  refine ⟨path,result.result,⟨active,saved⟩,?_⟩
  rw [ok.pc,h.pc,BitVec.add_assoc]
  rfl

theorem select_pair (h : AtIndex c s i (scanChoice true)) (g : AtIndex d t i (scanChoice true))
    (same : Public c d) (hi : i < 4096) :
    ∃ u v es, Selected c s u i es ∧ Selected d t v i es ∧ es.length ≤ 30 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have dest : s.reg 9#5 = t.reg 9#5 :=
    h.running.regs.dest.trans ((congrArg Request.result same.req).trans g.running.regs.dest.symm)
  have addr : polyAddr s = polyAddr t := by rw [h.input,g.input,same.req]
  have pub : hitEvents s = hitEvents t ∧ (hitEvents s).length ≤ 30 := by
    exact hit_public s t pc dest
      (h.running.regs.poly.trans ((congrArg Request.poly same.req).trans g.running.regs.poly.symm))
      (h.indexEq.trans g.indexEq.symm)
  refine ⟨_,execute hitCopy t,_,select_checked h hi,?_,pub.2⟩
  rw [pub.1]
  exact select_checked g hi

end Crypto.Kzg.Evaluate.RISCV64
