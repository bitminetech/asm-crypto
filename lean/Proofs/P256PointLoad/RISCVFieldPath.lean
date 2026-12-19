import Proofs.P256PointLoad.RISCVFieldGrants

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute data_grants_of_events aligned_add)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointLoad.ARM64 (FieldOp plan)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

theorem operation_plan (i : Fin 9) : operationAt i = (plan i).operation := by
  have matching : ∀ j : Fin 9, operationAt j = (plan j).operation := by decide +kernel
  exact matching i

def argumentTrace (i : Fin 9) (s : CPU) : List (List Crypto.RISCV64.Access) :=
  Crypto.AES128CTR.RISCV64.observations ((callPath i).map Crypto.AES128CTR.RISCV64.Op.core) s

def fieldTrace (i : Fin 9) (s : CPU) : List (List Crypto.RISCV64.Access) :=
  argumentTrace i s ++ Crypto.AES128CTR.RISCV64.observations (fieldCode (operationAt i)) (entered i s)

theorem enter_observed {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (i : Fin 9) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i)) :
    Native c s (argumentTrace i s) (entered i s) := by
  have checked : ∀ j : Fin 9, Crypto.P256.ModAdd.RISCV64.Linked.checkFragment frameImage (argumentOffset j)
      ((callPath j).map Crypto.AES128CTR.RISCV64.Op.core) = true := by decide +kernel
  have run : execute (callPath i) s = entered i s := by
    simp only [callPath, Crypto.X25519.Add.RISCV64.execute_append, entered]
    rfl
  rw [← run]
  apply parent_observed engine.geometry site (checked i)
  apply data_grants_of_events
  rw [call_observations]
  simp

theorem callee_grants {base : Addr} {c : Invocation base} {s : CPU}
    (geometry : SegmentState c s) (op : FieldOp) :
    Crypto.Poly1305.RISCV64.CodeGrants (fieldImage op) ((Image.field op).address base) s := by
  have aligned : (BitVec.ofNat 64 (fieldOffset op)).toNat % 2 = 0 := by cases op <;> decide
  have exe := geometry.image.executable (.field op)
  have bytes : (Image.field op).bytes = fieldImage op := rfl
  refine ⟨?_, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  · change (base + BitVec.ofNat 64 (fieldOffset op)).toNat % 2 = 0
    rw [BitVec.toNat_add]
    have start := c.codeAligned
    omega
  intro j within
  exact (allPerm_true_iff _ _ _ _).mp exe j (by rw [bytes]; omega)

theorem run_child {base : Addr} {c : Invocation base} {s : CPU} (engine : Engine c s)
    (i : Fin 9) (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (values : Crypto.Secp256k1.PointDouble.RISCV64.Operands (operationAt i) (entered i s)) :
    ∃ words,
      Native c s (fieldTrace i s) (Crypto.Secp256k1.PointDouble.RISCV64.fieldRun (operationAt i) (entered i s)) ∧
      Crypto.Secp256k1.PointDouble.RISCV64.FieldEffect (operationAt i) (entered i s) (Crypto.Secp256k1.PointDouble.RISCV64.fieldRun (operationAt i) (entered i s)) words := by
  let callee := entered i s
  let op := operationAt i
  have before := enter_observed engine i site
  have geometry := before.keeps_geometry engine.geometry
  have call := enter_call_effect i base s site
  have atChild : callee.pc = (Image.field op).address base := by
    rw [show callee.pc = _ from call.pc, target_operation]
    rfl
  have permitted := (child_layout engine i site).data geometry op
  have path := field_replay (op := op) atChild (geometry.image.code (.field op)) (callee_grants geometry op) permitted
  have body : Native c callee _ (Crypto.Secp256k1.PointDouble.RISCV64.fieldRun op callee) :=
    Native.segment (i := .field op) geometry path
  obtain ⟨words, effect⟩ := Crypto.Secp256k1.PointDouble.RISCV64.field_effect op callee values
  exact ⟨words, before.append body, effect⟩

theorem entered_preserves (i : Fin 9) (s : CPU) :
    (entered i s).reg 18 = s.reg 18 ∧ (entered i s).reg 9 = s.reg 9 ∧ (entered i s).reg 27 = s.reg 27 := by
  have prep := prepare_arguments i s
  change _ ∧ _ ∧ _
  constructor
  · change ((execute (callArguments i) s).put 1 _).reg 18 = _
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put] using prep.input
  · constructor
    · change ((execute (callArguments i) s).put 1 _).reg 9 = _
      simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put] using prep.output
    · change ((execute (callArguments i) s).put 1 _).reg 27 = _
      simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put] using prep.pool

end Crypto.P256.PointLoad.RISCV64
