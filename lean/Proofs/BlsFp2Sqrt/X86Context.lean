import Proofs.BlsFp2Sqrt.X86PreparePath
import Proofs.BlsFp2Inverse.X86InverseCall

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)

set_option maxRecDepth 16000

structure Context {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  loaded : ∀ i, loaded (codeBytes i) (codeBase base i) s
  constants : ∀ p, X86_64.constants base p → s.mem.read p = c.cpu.mem.read p

theorem Context.initial {base : Val} (c : Invocation base) : Context c c.cpu :=
  ⟨c.loaded, fun _ _ => rfl⟩

theorem const_readonly {base : Val} (c : Invocation base) (p : Val) (held : constants base p) :
    ¬c.authority.writable p :=
  fun h => c.exclusiveShared p (c.permissions.write p h) (.inr (.inl held))

theorem Context.advance {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (ctx : Context c s) (walk : LinkedReplay (family base) c.authority s events t) : Context c t :=
  ⟨fun i => walk.keeps_code ⟨(c.codeRights i).code, (c.codeRights i).separate⟩ (ctx.loaded i),
    fun p h => (walk.keeps_unwritable p (const_readonly c p h)).trans (ctx.constants p h)⟩

theorem Context.inverse_exponent {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s) :
    (readLimbs s.mem (inverseExponent base).base).value = Crypto.BlsFpNeg.modulus - 2 := by
  have equal := limbs_kept c.cpu.mem s.mem (inverseExponent base) c.inverseLiteral.extent (by change 48 ≤ 48; decide)
    (fun p h => ctx.constants p (.inr (.inr (.inl h))))
  rw [equal]
  exact c.inversePower

theorem Context.one {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s) :
    (readLimbs s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne := by
  have equal := limbs_kept c.cpu.mem s.mem (oneArea base) c.one.extent (by change 48 ≤ 48; decide)
    (fun p h => ctx.constants p (.inr (.inr (.inr (.inl h)))))
  rw [equal]
  exact c.oneValue

theorem pool_size (base : Val) : (poolArea base).bytes = 56 := by
  unfold poolArea BlsFpPow.X86_64.Standard.poolArea
  cases build.adx <;> rfl

theorem Context.pool {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s) :
    readLimbs s.mem (poolArea base).base = Crypto.BlsFpNeg.modulusWords := by
  have eq := limbs_kept c.cpu.mem s.mem (poolArea base) c.pool.extent (by rw [pool_size]; decide)
    (fun p h => ctx.constants p (.inr (.inr (.inr (.inr (.inl h))))))
  exact eq.trans c.modulusValue

theorem Context.inverse {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s) :
    s.mem.readSize .q ((poolArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  have eq := Crypto.P256.ModPow.X86_64.read_word_of_agreement c.cpu.mem s.mem (poolArea base)
    c.pool.extent (fun p h => ctx.constants p (.inr (.inr (.inr (.inr (.inl h)))))) 48 (by rw [pool_size])
  exact eq.trans c.inverseValue

theorem Context.add_modulus {base : Val} {c : Invocation base} {s : Cpu} (ctx : Context c s) :
    readLimbs s.mem (addPool base).base = Crypto.BlsFpNeg.modulusWords := by
  have eq := limbs_kept c.cpu.mem s.mem (addPool base) c.addLiteral.extent (by change 48 ≤ 48; decide)
    (fun p h => ctx.constants p (.inr (.inr (.inr (.inr (.inr h))))))
  exact eq.trans c.addValue

theorem slot_valid {base : Val} (c : Invocation base) (i : Fin 4) : (slot c.cpu i).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by have := i.isLt; change 1016 + 48 * Fin.val i + 48 ≤ 1264; omega)

theorem slot_inside {base : Val} (c : Invocation base) (i : Fin 4) (p : Val)
    (held : (slot c.cpu i).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c)
    (by have := i.isLt; change 1016 + 48 * Fin.val i + 48 ≤ 1264; omega) p held

theorem slot_aligned {base : Val} (c : Invocation base) (i : Fin 4) : (slot c.cpu i).base.toNat % 8 = 0 := by
  have top := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 1264 c.stackAvailable
  have sp := c.stackAligned
  change ((frame c.cpu).base + BitVec.ofNat 64 (1016 + 48 * Fin.val i)).toNat % 8 = 0
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  change (frame c.cpu).base.toNat + 1264 = _ at top
  omega

end Crypto.BlsFp2Sqrt.X86_64
