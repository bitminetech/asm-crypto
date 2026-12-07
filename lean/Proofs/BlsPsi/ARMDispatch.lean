import Proofs.BlsPsi.ARMLinked
import Proofs.BlsPsi.ARMFragments

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)

def callTarget (base : Address) (site : Site) : Address := childBase base site.delta

def entered (site : Site) (s : State) : State := execute (.bl site.branch) s

theorem dispatch_pc {base : Address} {site : Site} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 site.offset) :
    (entered site s).pc = callTarget base site := by
  have delta : BitVec.ofNat 64 site.offset + site.branch = BitVec.ofInt 64 site.delta := by
    cases site <;> decide +kernel
  rw [entered,call_state]
  change s.pc+site.branch = _
  rw [pc,BitVec.add_assoc,delta]
  rfl

theorem entered_return (site : Site) (s : State) :
    (entered site s).readReg64 .lr = s.pc+4#64 := by
  simp (config := {decide := true}) [entered,call_state,State.setPC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,Reg.lr]

theorem entered_register (site : Site) (s : State) (r : Reg) (different : r ≠ .lr) :
    (entered site s).readReg64 r = s.readReg64 r := by
  rw [entered,call_state]
  cases r <;> simp_all [State.setPC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,Reg.lr]

theorem entered_mem (site : Site) (s : State) : (entered site s).mem = s.mem := by
  rw [entered,call_state]
  rfl

theorem entered_sp (site : Site) (s : State) : (entered site s).sp = s.sp := by
  rw [entered,call_state]
  rfl

theorem entered_active (site : Site) (s : State) : (entered site s).status = s.status := by
  rw [entered,call_state]
  rfl

def dispatchEvent (base sp : Address) (site : Site) : InstructionObservation :=
  ⟨base+BitVec.ofNat 64 site.offset,callTarget base site,sp,sp,[]⟩

theorem dispatch_run {base : Address} {site : Site} {s : State}
    (pc : s.pc = base+BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s [dispatchEvent base s.sp site] (entered site s) := by
  have fit : site.offset < 2^64 := by cases site <;> decide +kernel
  have run := linked_call pc fit live loaded (dispatch_checked site)
  have observe : instructionObservation (.bl site.branch) s = dispatchEvent base s.sp site := by
    change (⟨s.pc,(entered site s).pc,s.sp,(entered site s).sp,[]⟩ : InstructionObservation) = _
    rw [entered_sp,dispatch_pc pc,pc]
    rfl
  rw [observe] at run
  exact run

end Crypto.BlsPsi.ARM64
