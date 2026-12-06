import Proofs.Poly1305.RISCV64TraceFlow
import Proofs.KzgShiftVals.RISCVProduct

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Poly1305.RISCV64 (Op execute Replay CodeGrants loaded fragment_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

inductive Site
  | value | power

def Site.operands : Site → List Op
  | .value => valueOperands
  | .power => powerOperands

def Site.start : Site → Nat
  | .value => 0x4a
  | .power => 0x58

def Site.offset : Site → Nat
  | .value => riscvValueCall
  | .power => riscvPowerCall

def Site.code (site : Site) : List Op := site.operands ++ [nearCall site.offset]

def Site.called (site : Site) (s : CPU) : CPU := execute site.code s

theorem Site.prepare (site : Site) (s : CPU) :
    site.called s = (nearCall site.offset).step (execute site.operands s) := by
  rw [Site.called, Site.code, execute_append]
  rfl

theorem Site.call_effect (site : Site) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    (nearCall site.offset).step s =
      {s.put 1#5 (base + BitVec.ofNat 64 (site.offset + 4)) with pc := multiplyBase base} := by
  change {s.put 1#5 (s.pc + 4#64) with pc := (s.pc +
    BitVec.ofInt 64 (riscvMultiplyDelta - site.offset))} = _
  rw [pc, multiplyBase, BitVec.add_assoc, BitVec.add_assoc]
  cases site <;> rfl

theorem Site.prepare_pc (site : Site) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    (execute site.operands s).pc = base + BitVec.ofNat 64 site.offset := by
  cases site
  · change (valueArguments s).pc = _
    rw [(value_arguments s).pc, pc, BitVec.add_assoc]
    rfl
  · change (powerArguments s).pc = _
    rw [(power_arguments s).pc, pc, BitVec.add_assoc]
    rfl

theorem Site.transfer (site : Site) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (image : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s) :
    Path base s (Crypto.Poly1305.RISCV64.observations site.code s) (site.called s) := by
  obtain ⟨events, replay⟩ :=
    fragment_replay (ops := site.code) (by cases site <;> decide +kernel) pc image rights
      (by cases site <;> exact ⟨rfl, rfl, rfl, by first | exact ⟨rfl, rfl, trivial⟩ | exact ⟨rfl, trivial⟩⟩)
  exact replay.observations_eq ▸ Path.single .shift replay

end Crypto.Kzg.ShiftVals.RISCV64
