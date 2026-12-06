import Proofs.KzgShiftVals.ARMLoopPaths

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul.ARM64 (modulusRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure Readable (m : Memory) (r : Region) : Prop where
  valid : r.Valid
  size : 32 ≤ r.bytes
  allows : ∀ p, r.Contains p → m.canRead p 1 = true

structure Writable (m : Memory) (r : Region) : Prop where
  valid : r.Valid
  size : r.bytes = 32
  allows : ∀ p, r.Contains p → m.canWrite p 1 = true

theorem readable_value {base : Word} {c : Invocation base} {m : Memory}
    (effects : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) (i : Nat) (fits : i < c.n) :
    Readable m (scalarArea c i) :=
  ⟨scalar_valid c fits, Nat.le_refl _, fun p h => effects.readings p 1 (c.valuesReadable p (scalar_inside c fits p h))⟩

theorem writable_value {base : Word} {c : Invocation base} {m : Memory}
    (effects : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) (i : Nat) (fits : i < c.n) :
    Writable m (scalarArea c i) :=
  ⟨scalar_valid c fits, rfl, fun p h => (effects.writings p 1).trans (c.valuesWritable p (scalar_inside c fits p h))⟩

theorem readable_power {base : Word} {c : Invocation base} {m : Memory}
    (effects : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) :
    Readable m (localPower c.cpu) :=
  ⟨local_valid c, Nat.le_refl _, fun p h => effects.readings p 1 (c.stackReadable p (local_inside c p h))⟩

theorem writable_power {base : Word} {c : Invocation base} {m : Memory}
    (effects : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) :
    Writable m (localPower c.cpu) :=
  ⟨local_valid c, rfl, fun p h => (effects.writings p 1).trans (c.stackWritable p (local_inside c p h))⟩

theorem readable_factor {base : Word} {c : Invocation base} {m : Memory}
    (effects : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) :
    Readable m (factorArea c.cpu) :=
  ⟨c.factorValid, Nat.le_refl _, fun p h => effects.readings p 1 (c.factorReadable p h)⟩

private theorem pool_member (base : Word) : modulusRegion (multiplyBase base) ∈ fixedRegions base := by simp [fixedRegions]

private theorem pool_inverse {base : Word} {c : Invocation base} {m : Memory}
    (effects : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) :
    m.read64 ((modulusRegion (multiplyBase base)).base + 32#64) =
      BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse := by
  let pool := modulusRegion (multiplyBase base)
  have same : m.read64 (pool.base + 32#64) = c.cpu.mem.read64 (pool.base + 32#64) := by
    apply read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have within := caller_region_contains_offset pool (c.fixedValid pool (pool_member base))
      (32 + i.val) (by change 32 + i.val < 40; omega)
    exact effects.untouched _ (fixed_untouched c pool (pool_member base) _ within)
  exact same.trans c.inverseMatch

theorem execute_product {base : Word} (c : Invocation base) (s : State) (out a b : Region)
    (site : s.pc = multiplyBase base) (active : s.status = .Running)
    (dest : s.readReg64 .x0 = out.base) (left : s.readReg64 .x1 = a.base) (right : s.readReg64 .x2 = b.base)
    (loaded : (imageAt base .multiply).CodeLoaded s.mem)
    (ambient : MemoryChange c.cpu.mem s.mem (scope base c.cpu c.n).exclusive)
    (write : Writable s.mem out) (readA : Readable s.mem a) (readB : Readable s.mem b)
    (bounded : (readLimbs s.mem b.base).value < modulus) :
    ∃ trace, trace.length = 218 ∧
      Crypto.Poly1305.ARM64.Replay (imageAt base .multiply) s Crypto.Kzg.FrMul.ARM64.code trace (product s) ∧
      LinkedExecution (imageAt base) s trace (product s) ∧ Product s (product s) ∧
      MemoryChange s.mem (product s).mem out.Contains := by
  let pool := modulusRegion (multiplyBase base)
  have member : pool ∈ fixedRegions base := pool_member base
  have poolValid := c.fixedValid pool member
  have poolRead (p : Word) (inside : pool.Contains p) :=
    ambient.readings p 1 (c.fixedReadable pool member p inside)
  have poolSame := ambient.read_scalar poolValid (by change 32 ≤ 40; decide) (fixed_untouched c pool member)
  have compatible := operands_of_regions s out a b site dest left right write.valid readA.valid readB.valid
    write.size.ge readA.size readB.size readA.allows readB.allows write.allows poolValid poolRead
    (poolSame.trans c.modulusMatch) (pool_inverse ambient) bounded
  obtain ⟨trace, replay, path, effect⟩ := product_replay site loaded active compatible
  refine ⟨trace, replay.event_count.trans Crypto.Kzg.FrMul.ARM64.verified_code.1, replay, path, effect, ?_⟩
  obtain ⟨words, wrote⟩ := effect.writes
  rw [wrote, dest]
  have extent : out = ⟨out.base, 32⟩ := congrArg (Region.mk out.base) write.size
  exact extent.symm ▸ write_scalar _ _ _ (extent ▸ write.valid)

end Crypto.Kzg.ShiftVals.ARM64
