import Proofs.KzgFrToBytes.X86Nested
import Proofs.KzgFrCanonical.X86Equal

namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

def childFinish {base : Val} (c : Invocation base) := Crypto.Kzg.FrCanonical.X86_64.finished c.child.cpu

theorem Invocation.child_path {base : Val} (c : Invocation base) :
    ∃ first product tail, Crypto.Kzg.FrCanonical.X86_64.Path c.child first product tail ∧
      Crypto.Kzg.FrCanonical.X86_64.Result c.child (childFinish c) := by
  obtain ⟨first, product, tail, path⟩ := Crypto.Kzg.FrCanonical.X86_64.native_path c.child
  have same : KeepsBorrowed (Crypto.Kzg.FrCanonical.X86_64.scope (canonicalBase base) c.child.cpu)
      (childFinish c).mem.read (childFinish c).mem.read := fun _ _ => rfl
  have result := Crypto.Kzg.FrCanonical.X86_64.transport c.child same path.linked.keeps_platform
  have fixed : ({(childFinish c) with mem := (childFinish c).mem} : Cpu) = childFinish c := by
    cases childFinish c; rfl
  exact ⟨first, product, tail, path, fixed ▸ result⟩

theorem Invocation.child_return {base : Val} {c : Invocation base}
    (result : Crypto.Kzg.FrCanonical.X86_64.Result c.child (childFinish c)) :
    (childFinish c).rip = continueAt base ∧ (childFinish c).regs.get .rsp = locals c.cpu ∧
      (childFinish c).ms = none ∧ (childFinish c).regs.get .rbx = (outputRegion c.cpu).base := by
  have link : (childFinish c).rip = (called c.cpu).mem.readSize .q ((called c.cpu).regs.get .rsp) := result.pc
  have atStack : (childFinish c).regs.get .rsp = (called c.cpu).regs.get .rsp + 8#64 := result.stack
  have above := Crypto.Kzg.FrCanonical.X86_64.literal_relative c.cpu
  have saved : (childFinish c).regs.get .rbx = (called c.cpu).regs.get .rbx := result.saved 0
  exact ⟨link.trans (child_link c), atStack.trans ((congrArg (· + 8#64) c.ready.stack).trans above.symm),
    result.live, saved.trans c.ready.savedOutput⟩

end Crypto.Kzg.FrToBytes.X86_64
