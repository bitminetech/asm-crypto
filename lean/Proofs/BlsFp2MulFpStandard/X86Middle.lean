import Proofs.BlsFp2MulFpStandard.X86ScalarSpec

namespace Crypto.BlsFp2MulFpStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add.X86_64 (remembered keepPointers lea_reg)
open Crypto.HMACSHA256.X86_64 (saveRegister)
open Crypto.X86_64 (savedReg)

set_option maxRecDepth 10000

def setUpper (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx + 48#64)).set .rsi (s.regs.get .rbp)).set .rdx (s.regs.get .r12 + 48#64)
    rip := s.rip + 13#64}

theorem upper_effect (s : Cpu) (live : s.ms = none) : execute upperArgs s = setUpper s := by
  simp (config := {decide := true}) [upperArgs, execute, setUpper, lea_reg, live,
    Regs.get_set_ne, BitVec.add_assoc]

theorem wrapper_loaded_authority {sha : Bool} {base : Val} (c : Call sha base) :
    Crypto.X86_64.Linked.CodeAuthority (imageBytes sha .wrapper) (imageAddress sha base .wrapper)
      (clipped c) := ⟨(wrapper_authority c).code, executable_read_only c⟩

theorem low_bases {sha : Bool} {base : Val} (c : Call sha base) (t : Cpu)
    (ready : Ready c false (invoked sha base false (entered c.cpu)))
    (result : ScalarEffects ready t) :
    t.regs.get .rbx = (left c.cpu).base ∧ t.regs.get .rbp = (right c.cpu).base ∧
      t.regs.get .r12 = (dst c.cpu).base := by
  have a := result.saved (0 : Fin 6)
  have b := result.saved (1 : Fin 6)
  have out := result.saved (2 : Fin 6)
  change t.regs.get .rbx = (invoked sha base false (entered c.cpu)).regs.get .rbx at a
  change t.regs.get .rbp = (invoked sha base false (entered c.cpu)).regs.get .rbp at b
  change t.regs.get .r12 = (invoked sha base false (entered c.cpu)).regs.get .r12 at out
  rw [branch_preserves_reg _ _ _ _ .rbx (by decide)] at a
  rw [branch_preserves_reg _ _ _ _ .rbp (by decide)] at b
  rw [branch_preserves_reg _ _ _ _ .r12 (by decide)] at out
  simpa (config := {decide := true}) [entered, spills, saveRegister, remembered, left, right, dst,
    Regs.get_set_ne, Regs.get_set_same] using And.intro a (And.intro b out)

theorem upper_position {sha : Bool} {base : Val} (c : Call sha base) (t : Cpu)
    (pc : t.rip = resume base false) (sp : t.regs.get .rsp = c.cpu.regs.get .rsp - 24#64) (live : t.ms = none)
    (a : t.regs.get .rbx = (left c.cpu).base) (b : t.regs.get .rbp = (right c.cpu).base)
    (out : t.regs.get .r12 = (dst c.cpu).base) :
    Positioned c true (setUpper t) := by
  refine ⟨?_, ?_, live, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [setUpper, pc, sp, a, b, out, lane, offset,
      Crypto.HMACSHA256.regionSlice, callOffset, resume, BitVec.add_assoc, Regs.get_set_same, Regs.get_set_ne]

theorem upper_segment {sha : Bool} {base : Val} (c : Call sha base) {t : Cpu} {prev : List Crypto.X86_64.Event}
    (prior : LinkedReplay (family sha base) (clipped c) c.cpu prev t)
    (pc : t.rip = resume base false) (live : t.ms = none) :
    ∃ trace, Replay (bytes sha) base (clipped c) t upperArgs trace (setUpper t) ∧
      LinkedReplay (family sha base) (clipped c) t trace (setUpper t) := by
  have code := prior.keeps_code (wrapper_loaded_authority c) c.wrapperLoaded
  obtain ⟨trace, replay, linked⟩ := wrapper_segment (fragments sha).2.1 pc code (wrapper_authority c)
    (by exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩)
    (by rw [upper_effect _ live]; exact live)
  rw [upper_effect _ live] at replay linked
  exact ⟨trace, replay, linked⟩

end Crypto.BlsFp2MulFpStandard.X86_64
