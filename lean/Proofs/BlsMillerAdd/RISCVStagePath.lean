import Proofs.BlsMillerAdd.RISCVFillPath
import Proofs.BlsMillerAdd.Segments

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 910000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (observations observations_length DataGrants)
open Crypto.BlsG2Double.RISCV64 (aesOps loop_count)
open Crypto.BlsG2Add.RISCV64 (execute_keeps_reg)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Context Path fragment_path sumAnchor)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

variable {start other s t : CPU} {own : Nat} {l : Layout}

theorem z_ready (a : Ready start l own s 216) : ZReady start l own (afterQ s) := by
  have b := a.ctx.bounds
  obtain ⟨mem,dst,pc⟩ := q_effect b.space.valid b.kind a.pointers (base := start.pc) a.pc
  exact ⟨a.ctx.advance (q_path a),pc,dst,(a.ctx.one rfl).after_q b.space b.kind mem⟩

theorem t_ready (a : Ready start l own s 216) : TReady start l own (afterOne (afterQ s)) := by
  have z := z_ready a
  obtain ⟨_,dst,pc⟩ := one_effect z.pc z.dst z.pool
  exact ⟨z.ctx.advance z.path,keep_pointers a.pointers (fun r h => (stage_registers s r h).2.1),pc,dst⟩

def jumpOps := sumArgs ++ [sumCall]

theorem jump_eq (s : CPU) : execute jumpOps s = sumEntry s := by
  unfold jumpOps execute
  rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

def stageEvents (s : CPU) :=
  qEvents s ++ oneEvents (afterQ s) ++ tEvents (afterOne (afterQ s)) ++
  observations (aesOps jumpOps) (stagedState s)

def stageCount : Nat :=
  copyQ.length + 24 * copyCycle.length + (oneSetup.length + 6 * oneCycle.length) +
    (copyT.length + 36 * copyCycle.length) + jumpOps.length

theorem stage_length (s : CPU) : (stageEvents s).length = stageCount := by
  simp only [stageCount,stageEvents,qEvents,oneEvents,tEvents,List.length_append,
    observations_length,loop_count,aesOps,List.length_map]

theorem stage_end (a : Ready start l own s 216) : (stagedState s).pc = start.pc + 286#64 :=
  (stage_result a.ctx.bounds.space.valid a.ctx.bounds.kind a.pointers
    (base := start.pc) a.pc (z_ready a).pool).2.2

theorem stage_path (a : Ready start l own s 216) :
    Path true start s (stageEvents s) (sumEntry (stagedState s)) := by
  have first := ((q_path a).append (z_ready a).path).append (t_path (t_ready a))
  have back := fragment_path (ops := jumpOps) (off := 286) (first.keeps_placed a.ctx.placed)
    (stage_end a) exact_fragments.2.2.2.2.2.2.1 (DataGrants.no_memory _ _ rfl)
  rw [jump_eq] at back
  exact first.append back

theorem stage_public (a : Ready start l own s 216) (b : Ready other l own t 216)
    (pc : start.pc = other.pc) : stageEvents s = stageEvents t := by
  have last : (stagedState s).pc = (stagedState t).pc := by rw [stage_end a,stage_end b,pc]
  exact congrArg₂ List.append (congrArg₂ List.append
    (congrArg₂ List.append (q_public a b pc) ((z_ready a).public (z_ready b) pc))
    (t_public (t_ready a) (t_ready b) pc))
    (free_public (ops := jumpOps) (by decide +kernel) (by decide +kernel) last)

def intact (r : Reg) : Bool := guarded r && safe jumpOps r

theorem stage_reg (s : CPU) (r : Reg) (ok : intact r = true) :
    (sumEntry (stagedState s)).reg r = s.reg r := by
  simp only [intact,Bool.and_eq_true] at ok
  rw [← jump_eq]
  exact (execute_keeps_reg _ jumpOps r ok.2).trans (stage_registers s r ok.1).2.2

theorem stage_saved (s : CPU) (i : Fin 13) (nz : i.val ≠ 0) :
    (sumEntry (stagedState s)).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register :=
  stage_reg _ _ ((show ∀ j : Fin 13, j.val ≠ 0 → intact (frameSlot j.val).register = true
    by decide +kernel) i nz)

structure SumSite (start : CPU) (l : Layout) (own : Nat) (child : CPU) : Prop where
  ctx : Context true start l own child
  pc : child.pc = (sumAnchor start).pc
  link : child.reg 1 = start.pc + 298#64
  stack : BlsG2Add.RISCV64.stack child = l.spill
  sp : child.reg 2 = l.work
  first : (BlsG2Add.RISCV64.layout child).first = l.work + 288#64
  second : (BlsG2Add.RISCV64.layout child).second = l.work
  dst : (BlsG2Add.RISCV64.layout child).destination = l.t

theorem stage_site (a : Ready start (locations start) 720 s 216) :
    SumSite start (locations start) 720 (sumEntry (stagedState s)) := by
  have p := keep_pointers (t := stagedState s) a.pointers (fun r h => (stage_registers s r h).2.2)
  obtain ⟨pc,link,first,second,dst,_,stack⟩ := sum_entry start.pc _ start p (stage_end a)
  exact ⟨a.ctx.advance (stage_path a),pc,link,stack,(stage_reg s 2 (by decide)).trans a.pointers.sp,
    first,second,dst⟩

#print axioms z_ready
#print axioms t_ready
#print axioms jump_eq
#print axioms stage_length
#print axioms stage_end
#print axioms stage_path
#print axioms stage_public
#print axioms stage_reg
#print axioms stage_saved
#print axioms stage_site

end Crypto.BlsMillerAdd.RISCV64
