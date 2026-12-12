import Proofs.KzgFrPow.RISCVScan
import Proofs.KzgFrPow.RISCVRoundPreservation

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Kzg.FrInverse.RISCV64 (tableAddress)
open Crypto.Kzg.FrSub (modulus)

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.Poly1305.RISCV64 (CodeGrants aligned_add)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def exponentArea (s : CPU) : Region := ⟨s.reg 18#5, 32⟩

structure RoundResources (base : Addr) (s : CPU) (e : ExponentWords) : Prop where
  memory : RoundMemory base s
  code : LinkedCodeLoaded base s.mem
  powerExec : CodeGrants Routine.power.bytes (Routine.power.address base) s
  productExec : CodeGrants Routine.multiply.bytes (Routine.multiply.address base) s
  expExtent : (exponentArea s).Valid
  expAlign : (exponentArea s).base.toNat % 8 = 0
  expSeparate : (roundStack s).Disjoint (exponentArea s)
  expRead : ∀ p, (exponentArea s).Contains p → s.mem.canRead p 1 = true
  exponent : ExponentLoaded s e

theorem RoundResources.after_path {e : ExponentWords} {base : Addr} {s t : CPU} {events : List (List Access)}
    (resources : RoundResources base s e) (replay : LinkedReplay base s events t)
    (sp : t.reg 2#5 = s.reg 2#5) (exponentPtr : t.reg 18#5 = s.reg 18#5)
    (frame : ∀ p, ¬(roundStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (acc : (readLimbs t.mem (accumulator t)).value < modulus)
    (copy : (readLimbs t.mem (copyAddress t)).value < modulus) : RoundResources base t e := by
  have region : exponentArea t = exponentArea s := congrArg (fun p => (⟨p, 32⟩ : Region)) exponentPtr
  have stack : roundStack t = roundStack s := congrArg (fun p => (⟨p - 80#64, 176⟩ : Region)) sp
  refine ⟨resources.memory.after_path replay sp frame acc copy, replay.keeps_code resources.code,
    replay.keeps_exec resources.powerExec, replay.keeps_exec resources.productExec,
    region.symm ▸ resources.expExtent, region.symm ▸ resources.expAlign, stack.symm ▸ region.symm ▸ resources.expSeparate,
    ?_, ?_⟩
  · intro p h
    have eq (mem : Arm64.Memory) : (Access.read p .byte).permitted mem = mem.canRead p 1 := by
      simp [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one]
    have initial : (Access.read p .byte).permitted s.mem = true := by
      rw [eq]
      exact resources.expRead p (region ▸ h)
    have stable := replay.keeps_access (.read p .byte) initial
    rwa [eq] at stable
  · intro i
    have untouched := read_outside_round frame _ resources.expExtent resources.expSeparate
      (8 * i.val) (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
    change t.mem.read64 ((exponentArea t).base + _) = _
    rw [region, untouched]
    exact resources.exponent i

theorem RoundResources.after_control {e : ExponentWords} {base : Addr} {s t : CPU}
    (resources : RoundResources base s e) (memory : t.mem = s.mem)
    (stack : t.reg 2#5 = s.reg 2#5) (exponentPtr : t.reg 18#5 = s.reg 18#5) :
    RoundResources base t e := by
  have still : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 80#64, 176⟩ : Region)) stack
  have acc : accumulator t = accumulator s := stack
  have copy : copyAddress t = copyAddress s := congrArg (· + 32#64) stack
  have region : exponentArea t = exponentArea s :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) exponentPtr
  refine ⟨?_, ?_, ?_, ?_, region.symm ▸ resources.expExtent, region.symm ▸ resources.expAlign,
    still.symm ▸ region.symm ▸ resources.expSeparate, ?_, ?_⟩
  · refine ⟨still.symm ▸ resources.memory.frame, stack.symm ▸ resources.memory.aligned, ?_, ?_,
      resources.memory.pool, resources.memory.poolAligned, still.symm ▸ resources.memory.poolSeparate,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro p h
      rw [memory]
      exact resources.memory.stackRead p (still ▸ h)
    · intro p h
      rw [memory]
      exact resources.memory.stackWrite p (still ▸ h)
    · intro p h
      rw [memory]
      exact resources.memory.poolRead p h
    · rw [memory]; exact resources.memory.modulusMatches
    · rw [memory]; exact resources.memory.inverseMatches
    · rw [memory, acc]; exact resources.memory.canonicalAcc
    · rw [memory, copy]; exact resources.memory.canonicalCopy
  · rw [memory]; exact resources.code
  · exact ⟨resources.powerExec.align, memory.symm ▸ resources.powerExec.executable⟩
  · exact ⟨resources.productExec.align, memory.symm ▸ resources.productExec.executable⟩
  · intro p h
    rw [memory]
    exact resources.expRead p (region ▸ h)
  · intro i
    rw [memory, exponentPtr]
    exact resources.exponent i

theorem RoundResources.exponent_access {e : ExponentWords} {base : Addr} {s : CPU} (resources : RoundResources base s e) (i : Fin 256) :
    s.mem.canRead (tableAddress s i.val) 8 = true ∧ (tableAddress s i.val).toNat % 8 = 0 := by
  have space : 8 * (i.val / 64) + 8 ≤ 32 := by have := i.isLt; omega
  have offset : (BitVec.ofNat 64 (8 * (i.val / 64))).toNat % 8 = 0 := by rw [BitVec.toNat_ofNat]; omega
  exact ⟨caller_region_read s.mem _ resources.expExtent resources.expRead _ 8 space, aligned_add _ _ resources.expAlign offset⟩

theorem RoundResources.product {e : ExponentWords} {base : Addr} {s : CPU} (resources : RoundResources base s e) (site : ProductSite)
    (pc : s.pc = base + BitVec.ofNat 64 site.prepareOffset) : RoundProductReady site base s :=
  resources.memory.product_ready site pc resources.code resources.powerExec resources.productExec

def RoundResources.scan {e : ExponentWords} {base : Addr} {s : CPU}
    (resources : RoundResources base s e) : ScanResources base s e :=
  ⟨resources.code, resources.powerExec, resources.exponent, resources.exponent_access⟩

end Crypto.Kzg.FrPow.RISCV64
