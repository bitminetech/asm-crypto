import Proofs.BlsFpPow.RISCVStandardFrame

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index frameSlot_mem)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def reload (lane : FrameSlot) : Op :=
  .core (scalar (.load .double lane.register 2#5 (BitVec.ofNat 64 (816 + 8 * lane.index))) 4)

def release : Op := .core (scalar (.addi 2 2 928#64) 4)
def leave : Op := .core (scalar .ret 2)

def epilogue : List Op := (frameSlots.map reload) ++ [release, leave]

set_option maxRecDepth 16000 in
theorem epilogue_layout : (addresses epilogue 422).map parse = epilogue.map some := by decide +kernel

def restoreAddress (s : CPU) (lane : FrameSlot) : Addr :=
  s.reg 2#5 + BitVec.ofNat 64 (816 + 8 * lane.index)

theorem reload_effect (s : CPU) (lane : FrameSlot) :
    (reload lane).step s = (s.advance 4).put lane.register (s.mem.read64 (restoreAddress s lane)) := rfl

private theorem spill_registers : ∀ lane ∈ frameSlots, lane.register ≠ (0 : Reg) ∧ lane.register ≠ 2#5 := by
  decide +kernel

private theorem spill_unique : (frameSlots.map FrameSlot.register).Nodup := by decide +kernel

theorem reload_frame_fields (lanes : List FrameSlot) (s : CPU)
    (held : ∀ lane ∈ lanes, lane.register ≠ (2#5 : Reg)) :
    let out := execute (lanes.map reload) s
    out.pc = s.pc + BitVec.ofNat 64 (4 * lanes.length) ∧ out.mem = s.mem ∧ out.reg 2#5 = s.reg 2#5 := by
  induction lanes generalizing s with
  | nil => exact ⟨by simp [execute], rfl, rfl⟩
  | cons lane tail ih =>
    have props := ih ((reload lane).step s) (fun q h => held q (List.mem_cons_of_mem _ h))
    simp only [List.map_cons, execute, List.foldl_cons, List.length_cons] at props ⊢
    have mem : ((reload lane).step s).mem = s.mem := by rw [reload_effect]; rfl
    refine ⟨?_, props.2.1.trans mem, ?_⟩
    · rw [props.1, reload_effect]
      change s.pc + 4#64 + BitVec.ofNat 64 (4 * tail.length) = _
      rw [BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm (4#64)]
    · rw [props.2.2, reload_effect, Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 0),
        if_neg (Ne.symm (held lane List.mem_cons_self)), Crypto.RISCV64.reg_advance]

theorem reload_keeps (lanes : List FrameSlot) (s : CPU) (r : Reg)
    (held : ∀ lane ∈ lanes, lane.register ≠ r) :
    (execute (lanes.map reload) s).reg r = s.reg r := by
  induction lanes generalizing s with
  | nil => rfl
  | cons lane tail ih =>
    have rest := ih ((reload lane).step s) (fun v h => held v (List.mem_cons_of_mem _ h))
    change (execute (tail.map reload) ((reload lane).step s)).reg r = _
    rw [rest, reload_effect, Crypto.RISCV64.reg_put, if_neg (Ne.symm (held lane List.mem_cons_self)),
      Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl

private theorem reload_value (lanes : List FrameSlot) (s : CPU) (k : FrameSlot) (found : k ∈ lanes)
    (unique : (lanes.map FrameSlot.register).Nodup)
    (valid : ∀ q ∈ lanes, q.register ≠ (0 : Reg) ∧ q.register ≠ 2#5) :
    (execute (lanes.map reload) s).reg k.register = s.mem.read64 (restoreAddress s k) := by
  induction lanes generalizing s with
  | nil => simp at found
  | cons next rest ih =>
    have good := valid next List.mem_cons_self
    have goodRest (q : FrameSlot) (h : q ∈ rest) := valid q (List.mem_cons_of_mem _ h)
    rw [List.map_cons, List.nodup_cons] at unique
    change (execute (rest.map reload) ((reload next).step s)).reg k.register = _
    rcases List.mem_cons.mp found with rfl | later
    · rw [reload_keeps _ _ _ (fun q h eq => unique.1 (List.mem_map.mpr ⟨q, h, eq⟩)),
        reload_effect, Crypto.RISCV64.reg_put, if_neg good.1, if_pos rfl]
    · rw [ih _ later unique.2 goodRest, reload_effect, restoreAddress, restoreAddress,
        Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.reg_put,
        if_neg (by decide : (2#5 : Reg) ≠ 0), if_neg (Ne.symm good.2), Crypto.RISCV64.reg_advance]
      rfl

theorem reload_frame_word (s : CPU) (i : Fin 13) :
    (execute (frameSlots.map reload) s).reg (frameSlot i.val).register = s.mem.read64 (restoreAddress s (frameSlot i.val)) :=
  reload_value _ s _ (frameSlot_mem i) spill_unique spill_registers

set_option maxRecDepth 16000 in
theorem restore_slot_address {base : Addr} {c : Invocation base} {s : CPU} (frame : CallerFrame c s) (i : Fin 13) :
    restoreAddress s (frameSlot i.val) = (saveArea c.cpu).base + BitVec.ofNat 64 (8 * i.val) := by
  rw [restoreAddress, frame.work.stack, frameSlot_index i, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  change c.cpu.reg 2#5 - 928#64 + 816#64 = c.cpu.reg 2#5 - 1008#64 + 896#64
  bv_omega

end Crypto.BlsFpPow.RISCV64.Standard
