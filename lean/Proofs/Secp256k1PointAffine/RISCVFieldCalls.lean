import Proofs.Secp256k1PointAffine.RISCVCallEntry
import Proofs.P256PointLoad.RISCVFieldEffect

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants observations execute Op)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.RISCV64 (Operands fieldRun fieldRead fieldMemory)
open Crypto.Secp256k1.ModPow.RISCV64 (lift_product)
open Crypto.P256.ModMul.RISCV64 (CallGrants)
open Crypto.Ed25519.ScalarMul.RISCV64 (program reordered reorder_effect execute_eq image_checked nativeGrants)
open Crypto.Poly1305.RISCV64 (execute_keeps_register)

set_option maxRecDepth 17000
set_option maxHeartbeats 6000000

structure Normalized (base : Addr) (i : ProductIndex) (s t : CPU) : Prop where
  link : t.reg 1 = base + BitVec.ofNat 64 (callOffset i + 4)
  stack : t.reg 2 = s.reg 2
  memory : t.mem = s.mem
  output : t.reg 10 = slotAddress s (product i).output
  lhs : t.reg 11 = slotAddress s (product i).left
  rhs : t.reg 12 = slotAddress s (product i).right
  modulus : t.reg 13 = s.reg 21
  parentOutput : t.reg 9 = s.reg 9
  parentInput : t.reg 18 = s.reg 18
  parentModulus : t.reg 21 = s.reg 21
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem Entered.normalized {base} {i} {s t : CPU} (e : Entered base i s t) :
    Normalized base i s (reordered t) := by
  constructor
  · rw [reorder_effect]; exact e.link
  · rw [reorder_effect]; exact e.stack
  · exact e.memory
  · rw [reorder_effect]; exact e.output
  · rw [reorder_effect]; exact e.lhs
  · rw [reorder_effect]; exact e.rhs
  · rw [reorder_effect]; exact e.modulus
  · rw [reorder_effect]; exact e.parentOutput
  · rw [reorder_effect]; exact e.parentInput
  · rw [reorder_effect]; exact e.parentModulus
  · rw [reorder_effect]; exact e.r22
  · rw [reorder_effect]; exact e.r23
  · rw [reorder_effect]; exact e.r24
  · rw [reorder_effect]; exact e.r25
  · rw [reorder_effect]; exact e.r26
  · rw [reorder_effect]; exact e.r27

structure ProductEffect (s t : CPU) (words : Words) : Prop where
  memory : t.mem = Crypto.P256.ModAdd.RISCV64.writeLimbs (fieldMemory .mul s) (s.reg 10) words
  value : words.value = Crypto.P256.ModMul.referenceValue (fieldRead s 13).value (fieldRead s 11).value (fieldRead s 12).value
  pc : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  input : t.reg 18 = s.reg 18
  pool : t.reg 21 = s.reg 21
  status : t.reg 10 = 0
  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

def performed (i : ProductIndex) (s : CPU) : CPU := execute program (entered i s)

def productEvents (i : ProductIndex) (s : CPU) : List (List Access) :=
  enteredEvents i s ++ observations program (entered i s)

private theorem lift_execute (ops : List Op) (s : CPU) :
    Crypto.P256.ModAdd.RISCV64.execute (ops.map Crypto.AES128CTR.RISCV64.Op.core) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact ih (op.step s)

private theorem native_eq (t : CPU) :
    execute program t = (fieldRun .mul (reordered t)).put 10 0 := by
  have eq : fieldRun .mul (reordered t) = execute Crypto.P256.ModMul.RISCV64.program (reordered t) :=
    lift_execute Crypto.P256.ModMul.RISCV64.program (reordered t)
  rw [eq]
  exact execute_eq t

private theorem completed (t u out z : CPU) (norm : u = reordered t)
    (finish : z = out.put 10 0) (actual : z = execute program t)
    (words : Words) (effect : Crypto.P256.PointLoad.RISCV64.FieldEffect .mul u out words) :
    ProductEffect u z words := by
  have keep (r : Crypto.RISCV64.Reg) (nz : r ≠ 0) (diff : r ≠ 10) :
      z.reg r = out.reg r := by
    rw [finish, Crypto.RISCV64.reg_put, if_neg nz, if_neg diff]
  have pcDone : z.pc = u.reg 1 := by rw [finish]; exact effect.pc
  refine ⟨?_, effect.value, pcDone,
    (keep 2 (by decide) (by decide)).trans effect.stack,
    (keep 9 (by decide) (by decide)).trans effect.output,
    (keep 18 (by decide) (by decide)).trans effect.input, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [finish]; exact effect.memory
  · rw [actual, norm]
    exact (execute_keeps_register program t 21 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)
  · rw [finish]; simp [Crypto.RISCV64.reg_put]
  · rw [actual, norm]
    exact (execute_keeps_register program t 22 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)
  · rw [actual, norm]
    exact (execute_keeps_register program t 23 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)
  · rw [actual, norm]
    exact (execute_keeps_register program t 24 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)
  · rw [actual, norm]
    exact (execute_keeps_register program t 25 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)
  · rw [actual, norm]
    exact (execute_keeps_register program t 26 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)
  · rw [actual, norm]
    exact (execute_keeps_register program t 27 (by decide +kernel)).trans (by rw [reorder_effect]; rfl)

theorem linked_field_call {base : Addr} {s : CPU} (i : ProductIndex)
    (site : s.pc = base + BitVec.ofNat 64 (argumentOffset i))
    (images : Loaded (imagesAt base) s.mem)
    (parent : CodeGrants ((imagesAt base).bytes .wrapper) base s)
    (child : CodeGrants ((imagesAt base).bytes (.leaf .multiply))
      ((imagesAt base).address (.leaf .multiply)) s)
    (grants : CallGrants (reordered (entered i s)))
    (inputs : Operands .mul (reordered (entered i s))) :
    ∃ words, Replay (imagesAt base) s (productEvents i s) (performed i s) ∧
      ProductEffect (reordered (entered i s)) (performed i s) words ∧
      (performed i s).pc = base + BitVec.ofNat 64 (callOffset i + 4) := by
  have before := entered_replay i site images parent
  have entry := entered_effect base i s site
  have childAddress := linked_multiplier base
  have pc : (entered i s).pc = (imagesAt base).address (.leaf .multiply) + BitVec.ofNat 64 0 := by
    rw [childAddress, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact entry.pc
  have allImages := before.keeps_code images
  have afterCode : Loaded (Crypto.Secp256k1.ModPow.RISCV64.imagesAt (powerBase base)) (entered i s).mem := by
    exact ⟨fun r => allImages.bytes (.leaf r), fun r => allImages.readOnly (.leaf r)⟩
  obtain ⟨events, body⟩ := Crypto.Poly1305.RISCV64.fragment_replay image_checked
    pc (allImages.bytes (.leaf .multiply)) (before.keeps_exec child) (nativeGrants _ grants)
  have result := embed_power (lift_product afterCode body)
  rw [body.observations_eq] at result
  obtain ⟨words, effect⟩ := Crypto.P256.PointLoad.RISCV64.field_effect .mul _ inputs
  have done : ProductEffect (reordered (entered i s)) (performed i s) words :=
    completed (entered i s) _ _ _ rfl (native_eq _) rfl _ effect
  exact ⟨words, before.append result, done, done.pc.trans entry.normalized.link⟩

end Crypto.Secp256k1.PointAffine.RISCV64
