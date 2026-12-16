import Proofs.KzgEvaluate.X86HitCopy
import Proofs.KzgEvaluate.HitLayout
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

def hitEvents (s : Cpu) := parentTrace hitCopy s
def hitJumpAt : Nat := 223

theorem AtIndex.input (h : AtIndex c s i (scanChoice true)) :
    polyAddr s = (slot c.req.input i).base := by
  rw [polyAddr,h.indexEq,h.running.regs.poly,scaled]
  exact BitVec.add_comm _ _

structure Selected (c : Context) (s t : Cpu) (i : Nat) (es : List (Event)) : Prop where
  path : c.Path s es t
  result : residue (view t) c.req.result = residue (view s) (slot c.req.input i).base
  running : Running c t
  pc : t.rip = c.base + BitVec.ofNat 64 hitJumpAt

theorem select_checked (h : AtIndex c s i (scanChoice true)) (hi : i < 4096) :
    Selected c s (execute hitCopy s) i (hitEvents s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have arg := (l.inputs hi).2
  have ok := hit_effect s r.live
  have grant : ReadWord c.auth (counter s) := by
    rw [r.regs.counter_eq]
    have z := space a.layout
    intro k hk
    exact a.read _ (.inr (z.inside _ (Crypto.ARM64.Imported.caller_region_contains_offset _ z.valid k hk)))
  have path : c.Path s (hitEvents s) (execute hitCopy s) := by
    refine Walk.main (fragment_replay (fragments c.adx).hitCopyOK h.pc a.code a.rights
      (hit_grants s _ r.live grant ?_ ?_) ok.live)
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
    ⟨(ok.stable .rsp (by decide) (by decide) (by decide) (by decide)).trans r.regs.stack,
      (ok.stable .rbx (by decide) (by decide) (by decide) (by decide)).trans r.regs.dest,
      (ok.stable .r12 (by decide) (by decide) (by decide) (by decide)).trans r.regs.point,
      (ok.stable .rbp (by decide) (by decide) (by decide) (by decide)).trans r.regs.poly,
      (ok.stable .r13 (by decide) (by decide) (by decide) (by decide)).trans r.regs.roots,
      (ok.stable .r14 (by decide) (by decide) (by decide) (by decide)).trans r.regs.factors,
      (ok.stable .r15 (by decide) (by decide) (by decide) (by decide)).trans r.regs.inverse⟩
  refine ⟨path,result.result,⟨active,saved,ok.live,r.mulCode,r.target,r.resume⟩,?_⟩
  rw [ok.pc,h.pc,BitVec.add_assoc]
  rfl

theorem select_pair (h : AtIndex c s i (scanChoice true)) (g : AtIndex d t i (scanChoice true))
    (same : Public c d) (hi : i < 4096) :
    ∃ u v es, Selected c s u i es ∧ Selected d t v i es ∧ es.length ≤ 30 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  have dest : s.regs.get .rbx = t.regs.get .rbx :=
    h.running.regs.dest.trans ((congrArg Request.result same.req).trans g.running.regs.dest.symm)
  have addr : polyAddr s = polyAddr t := by rw [h.input,g.input,same.req]
  have pub : hitEvents s = hitEvents t ∧ (hitEvents s).length ≤ 30 := by
    exact hit_public pc h.running.live g.running.live
      (h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)) addr dest
  refine ⟨_,execute hitCopy t,_,select_checked h hi,?_,pub.2⟩
  rw [pub.1]
  exact select_checked g hi

end Crypto.Kzg.Evaluate.X86_64
