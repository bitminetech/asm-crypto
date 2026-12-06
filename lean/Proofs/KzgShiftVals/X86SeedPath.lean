import Proofs.KzgShiftVals.X86PreludePath
import Proofs.KzgShiftVals.X86Child

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrInverse.X86_64 (copyOne copy_one_grants OneAccess region_data)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)

theorem seed_power_grants {base : Val} (c : Invocation base) :
    WrapperGrants c.authority seedPower (entered c.cpu) := by
  let s := entered c.cpu
  have initial := enter_fields c.cpu
  have startPC : s.rip = base + 23#64 := initial.rip.trans (by rw [c.pc])
  have live : s.ms = none := initial.live.trans c.live
  let t := located s
  have location := locate_effect startPC live
  have source : t.regs.get .rcx = (literalArea base).base := by
    change (located s).regs.get .rcx = _
    rw [location]
    simp
  have dest : t.regs.get .rdx = (powerArea c.cpu).base := by
    change (located s).regs.get .rdx = _
    rw [location]
    simpa using initial.stack
  have active : t.ms = none := (congrArg Cpu.ms location).trans live
  have literal : literalArea base ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have dat := copy_one_grants (a := c.authority) t active
    (fun off span => by
      change DataPermitted c.authority ⟨false, t.regs.get .rcx + BitVec.ofNat 64 off, 8⟩
      rw [source]
      exact region_data _ _ (c.fixedValid _ literal) false (fixed_read c literal) off 8 span)
    (fun off span => by
      change DataPermitted c.authority ⟨true, t.regs.get .rdx + BitVec.ofNat 64 off, 8⟩
      rw [dest, ← power_slice]
      change DataPermitted c.authority ⟨true, (stackArea c.cpu).base + BitVec.ofNat 64 48 + BitVec.ofNat 64 off, 8⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact stack_data c true (48 + off) 8 (by omega))
  have regular : WrapperGrants c.authority copyOne t := by
    obtain ⟨⟨a, ha, ap⟩, ⟨⟨b, hb, bp⟩, ⟨⟨d, hd, dp⟩, ⟨⟨e, he, ep⟩,
      ⟨⟨f, hf, fp⟩, ⟨⟨g, hg, gp⟩, ⟨⟨h, hh, hp⟩, ⟨⟨i, hi, ip⟩, _⟩⟩⟩⟩⟩⟩⟩⟩ := dat
    exact ⟨⟨a, ha, ap⟩, ⟨b, hb, bp⟩, ⟨d, hd, dp⟩, ⟨e, he, ep⟩,
      ⟨f, hf, fp⟩, ⟨g, hg, gp⟩, ⟨h, hh, hp⟩, ⟨i, hi, ip⟩, trivial⟩
  have shape : seedPower = locateOne ++ (copyOne ++ [zeroIndex]) := rfl
  rw [shape, wrapper_grants_append, wrapper_grants_append]
  exact ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩, regular, ⟨[], rfl, by simp⟩, trivial⟩

theorem seed_linked {base : Val} (c : Invocation base)
    (image : loaded x86Instructions base (entered c.cpu)) :
    LinkedReplay base c.authority (entered c.cpu) (wrapperEvents seedPower (entered c.cpu)) (seeded (entered c.cpu)) ∧
      Seeded (entered c.cpu) (seeded (entered c.cpu)) (literalArea base).base := by
  let s := entered c.cpu
  have initial := enter_fields c.cpu
  have pc : s.rip = base + BitVec.ofNat 64 23 := initial.rip.trans (by rw [c.pc])
  have live : s.ms = none := initial.live.trans c.live
  have literal : literalArea base ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have valid : (powerArea c.cpu).Valid := by
    rw [← power_slice]
    exact area_valid c (by decide : 48 + 32 ≤ 136)
  have separate : (literalArea base).Disjoint (powerArea c.cpu) := fun p h =>
    c.stackFixed _ literal p
      ⟨area_inside c (by decide : 48 + 32 ≤ 136) p ((power_slice c.cpu).symm ▸ h.2), h.1⟩
  have result := seed_fields pc live (c.fixedValid _ literal) (by rw [initial.stack]; exact valid)
    (by rw [initial.stack]; exact separate)
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have path := wrapper_fragment (ops := seedPower) (by decide +kernel) image rights pc result.live
    (seed_power_grants c)
  exact ⟨path, result⟩

end Crypto.Kzg.ShiftVals.X86_64
