import Proofs.X25519Invert.ARM64Operands

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open Crypto.Poly1305.ARM64 (call_state checkStraightLine_permitted)
open Crypto.X25519.Mul.Standard.ARM64 (Operands)
open Crypto.X25519.Mul.Standard.ARM64 (SerialResult StackRead StackWrite frame
  image_decodes inputLeft inputRight resultWords scratch)

def CallSite.callee (site : CallSite) (s : Arm64.State) := site.enter (site.prepare s)

theorem CallSite.prepare_frame (site : CallSite) (s : Arm64.State) :
    RegisterFrame nativeSaved s (site.prepare s) := by
  apply decoded_register_frame
  cases site <;> decide +kernel

theorem CallSite.enter_keeps {r : BitVec 5} (site : CallSite) (s : Arm64.State) (notLink : r ≠ 30#5) :
    (site.enter s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [CallSite.enter, CallSite.instruction, call_state, reg_set_pc, Arm64.Reg.lr, reg_write_gpr]
  by_cases zero : r = 31#5 <;> simp [notLink, zero, Arm64.State.readReg64, Arm64.RegFile.read]

theorem CallSite.enter_stack (site : CallSite) (s : Arm64.State) :
    (site.enter s).sp = s.sp := by
  rw [CallSite.enter, CallSite.instruction, call_state]
  rfl

structure MultiplyResources (s : Arm64.State) : Prop where
  arguments : Operands s
  stackAligned : s.spAligned = true
  localStack : StackRead s.mem (scratch s) ∧ StackWrite s.mem (scratch s)

theorem CallSite.runMultiply (site : CallSite) {base : BitVec 64} {s : Arm64.State}
    (atSite : s.pc = base + BitVec.ofNat 64 site.prepareOffset)
    (loaded : (image base).CodeLoaded s.mem)
    (multiplyLoaded : (mulImage (base + BitVec.ofNat 64 multiplyOffset)).CodeLoaded s.mem)
    (live : s.status = .Running) (resources : MultiplyResources (site.callee s)) :
    let called := site.callee s
    let out := runDecoded mulProgram called
    (∃ events, LinkedReplay base s events out) ∧
      SerialResult called out ∧
      Crypto.X25519.Mul.RepresentsProduct (inputLeft called).bytes (inputRight called).bytes
        (resultWords called).bytes ∧
      out.pc = base + BitVec.ofNat 64 site.offset + 4#64 ∧ out.sp = s.sp ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  let prep := site.prepare s
  let called := site.callee s
  obtain ⟨before, first, pc⟩ := site.prepare_replay atSite loaded live
  have args := site.prepare_effect s
  have atCall : prep.status = .Running := args.2.2.2.2.2.2.trans live
  have code : (image base).CodeLoaded prep.mem := first.keeps_code loaded
  have calleeCode : (mulImage (base + BitVec.ofNat 64 multiplyOffset)).CodeLoaded prep.mem :=
    first.keeps_code multiplyLoaded
  have entered := site.linkedCall pc code atCall
  obtain ⟨_, ⟨middle, body⟩, effect, value, ret⟩ :=
    site.multiplyReplay pc code atCall calleeCode resources.arguments resources.stackAligned resources.localStack
  have callee := LinkedReplay.ofLocal (routine := .multiply) body (checkStraightLine_permitted image_decodes)
  have saved := frame called
  have prepared := site.prepare_frame s
  refine ⟨⟨_, (first.append entered).append callee⟩, effect, value, ret.trans (congrArg (· + 4#64) pc), ?_, ?_, ?_⟩
  · exact effect.stack.trans ((site.enter_stack prep).trans args.2.2.2.2.1)
  · exact (saved.regs 19#5 (by decide)).trans
      ((site.enter_keeps prep (by decide : (19#5 : BitVec 5) ≠ 30#5)).trans (prepared.regs 19#5 (by decide)))
  · exact (saved.regs 20#5 (by decide)).trans
      ((site.enter_keeps prep (by decide : (20#5 : BitVec 5) ≠ 30#5)).trans (prepared.regs 20#5 (by decide)))

def productCall (site : CallSite) (s : Arm64.State) : Arm64.State :=
  runDecoded mulProgram (site.callee s)

end Crypto.X25519.Invert.ARM64
