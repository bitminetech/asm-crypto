import Proofs.KzgShiftVals.RISCVResources
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Reg Access reg_advance reg_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute observations loaded CodeGrants fragment_replay)
open Crypto.BlsG1Neg.RISCV64 (copyIterations copy_iterations)
open Crypto.Kzg.ShiftVals.ARM64 (MemoryChange write_scalar)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

def Site.copySetup : Site → List Op
  | .value => copyValue
  | .power => copyPower

def Site.copyOffset : Site → Nat
  | .value => 100
  | .power => 136

def Site.cursors (site : Site) (s : CPU) : CPU := execute site.copySetup s

def Site.written (site : Site) (s : CPU) : CPU := seeded (site.cursors s)

def Site.copyEvents (site : Site) (s : CPU) : List (List Access) :=
  observations site.copySetup s ++ observations (copyIterations 4) (site.cursors s)

structure CopySetup (s t : CPU) (dst : Addr) (width : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 width
  source : t.reg 29#5 = s.reg 2#5 + 32#64
  destination : t.reg 30#5 = dst
  count : t.reg 7#5 = 4#64
  memory : t.mem = s.mem
  preserved : ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), t.reg r = s.reg r

private theorem copy_setup_value (s : CPU) :
    Site.value.cursors s =
      ((((s.put 5#5 ((s.reg 20#5 <<< 5) + s.reg 9#5)).put 29#5 (s.reg 2#5 + 32#64)).put
        30#5 ((s.reg 20#5 <<< 5) + s.reg 9#5)).put 7#5 4#64).advance 14 := by
  simp (config := {decide := true}) [Site.cursors, Site.copySetup, copyValue, execute,
    Crypto.X25519.Add.RISCV64.scalar, move, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_advance, reg_put]
  simp [CPU.advance, CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

private theorem copy_setup_power (s : CPU) :
    Site.power.cursors s =
      (((s.put 29#5 (s.reg 2#5 + 32#64)).put 30#5 (s.reg 2#5)).put 7#5 4#64).advance 8 := by
  simp (config := {decide := true}) [Site.cursors, Site.copySetup, copyPower, execute,
    Crypto.X25519.Add.RISCV64.scalar, move, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_advance, reg_put]
  simp [CPU.advance, CPU.put, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

private theorem value_setup_fields (s : CPU) :
    CopySetup s (Site.value.cursors s) ((s.reg 20#5 <<< 5) + s.reg 9#5) 14 := by
  rw [copy_setup_value]
  refine ⟨rfl, by simp, by simp, by simp, rfl, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> simp

private theorem power_setup_fields (s : CPU) : CopySetup s (Site.power.cursors s) (s.reg 2#5) 8 := by
  rw [copy_setup_power]
  refine ⟨rfl, by simp, by simp, by simp, rfl, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> simp

def Site.copyDestination (site : Site) (s : CPU) : Addr :=
  match site with
  | .value => (s.reg 20#5 <<< 5) + s.reg 9#5
  | .power => s.reg 2#5

theorem Site.copy_fields (site : Site) (s : CPU) :
    CopySetup s (site.cursors s) (site.copyDestination s) (site.copyOffset - (site.offset + 4)) := by
  cases site
  · exact value_setup_fields s
  · exact power_setup_fields s

private theorem readback (m : Arm64.Memory) (dst : Addr) (w : Crypto.P256.ModAdd.Words) :
    readLimbs (writeLimbs m dst w) dst = w := by
  have word (i : Fin 4) := writeWords_word m dst (wordAt w) 4 i.val i.isLt (by decide)
  have first := word 0
  have second := word 1
  have third := word 2
  have fourth := word 3
  cases w
  simp [readLimbs, writeLimbs, wordAt] at first second third fourth ⊢
  exact ⟨first, second, third, fourth⟩

structure Copied (site : Site) (base : Addr) (src dst : Region) (s t : CPU) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 (site.copyOffset + 18)
  registers : ∀ r ∈ ([2#5, 9#5, 18#5, 19#5, 20#5] : List Reg), t.reg r = s.reg r
  value : readLimbs t.mem dst.base = readLimbs s.mem src.base
  memory : MemoryChange s.mem t.mem dst.Contains

set_option maxRecDepth 20000 in
theorem Site.copy_product (site : Site) {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (site.offset + 4))
    (image : loaded riscvInstructions base s) (rights : CodeGrants riscvInstructions base s)
    (src dst : Region) (sizeS : src.bytes = 32) (sizeD : dst.bytes = 32)
    (source : s.reg 2#5 + 32#64 = src.base) (destination : site.copyDestination s = dst.base)
    (read : ReadWindow s src) (write : WriteWindow s dst) (apart : src.Disjoint dst) :
    Path base s (site.copyEvents s) (site.written s) ∧ Copied site base src dst s (site.written s) := by
  let t := site.cursors s
  have fields := site.copy_fields s
  have srcAt : t.reg 29#5 = src.base := fields.source.trans source
  have dstAt : t.reg 30#5 = dst.base := fields.destination.trans destination
  have start : t.pc = base + BitVec.ofNat 64 site.copyOffset := by
    rw [show t.pc = _ from fields.pc, pc, BitVec.add_assoc]
    cases site <;> rfl
  obtain ⟨a, setup⟩ := fragment_replay (ops := site.copySetup) (by cases site <;> decide +kernel)
    pc image rights (by cases site <;> constructor <;> first | rfl | exact ⟨rfl, rfl, by first | trivial | exact ⟨rfl, rfl, trivial⟩⟩)
  obtain ⟨newCode, newRights⟩ := setup.keeps_code image rights
  have accessibleS : t.mem.canRead (t.reg 29#5) 32 = true := by
    rw [srcAt, show t.mem = s.mem from fields.memory]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read s.mem src read.valid read.allowed 0 32 (by omega)
  have accessibleD : t.mem.canWrite (t.reg 30#5) 32 = true := by
    rw [dstAt, show t.mem = s.mem from fields.memory]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_write s.mem dst write.valid write.allowed 0 32 (by omega)
  obtain ⟨b, copy⟩ := copy_replay (off := site.copyOffset) (by cases site <;> decide +kernel)
    4 t fields.count (by decide) start newCode newRights
    (seed_grants t (srcAt.symm ▸ read.alignment) (dstAt.symm ▸ write.alignment) accessibleS accessibleD)
  have srcRegion : (⟨t.reg 29#5, 32⟩ : Region) = src := by cases src; simp_all
  have dstRegion : (⟨t.reg 30#5, 32⟩ : Region) = dst := by cases dst; simp_all
  have finalMem := seed_memory t fields.count (srcRegion.symm ▸ read.valid) (dstRegion.symm ▸ write.valid)
    (srcRegion.symm ▸ dstRegion.symm ▸ apart)
  rw [dstAt, srcAt, show t.mem = s.mem from fields.memory] at finalMem
  have finalPC := (copy_iterations 4 t (by decide) fields.count).pc
  rw [if_neg (by decide : (4 : Nat) ≠ 0), start, BitVec.add_assoc] at finalPC
  have chain := (Path.single .shift setup).append (Path.single .shift copy)
  have trace : a ++ b = site.copyEvents s :=
    congrArg₂ List.append setup.observations_eq copy.observations_eq
  refine ⟨trace ▸ chain, ⟨?_, ?_, ?_, ?_⟩⟩
  · change (seeded t).pc = _
    cases site <;> exact finalPC
  · intro r held
    refine (copy.keeps_register r ?_).trans (fields.preserved r held)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · exact (congrArg (fun m => readLimbs m dst.base) finalMem).trans (readback _ _ _)
  · change MemoryChange s.mem (seeded t).mem dst.Contains
    rw [finalMem, ← dstRegion, dstAt]
    exact write_scalar _ _ _ (by rw [← sizeD]; exact write.valid)

end Crypto.Kzg.ShiftVals.RISCV64
