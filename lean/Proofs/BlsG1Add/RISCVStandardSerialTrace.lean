import Proofs.BlsG1Add.RISCVStandardSerial
import Proofs.BlsG1Add.RISCVStandardFrontTrace
import Proofs.BlsG1Add.RISCVStandardSelectorTrace

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5200000

namespace Crypto.BlsG1Add.Standard.RISCV64

open Crypto.BlsG1Add
open Crypto.BlsG1Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (observations Op)
open Public (publicPath public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow scalar)

theorem release_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (aesOps release) s = observations (aesOps release) t := by
  let lead := (aesOps release).dropLast
  let last : Op := .core (scalar .ret 2)
  have same : PublicFlow [2#5] s t := by
    refine ⟨pc,?_⟩
    intro q known
    obtain rfl := List.mem_singleton.mp known
    exact sp
  have proof := public_final_fetch (ops := lead) (last := last) (by decide +kernel) same (fun _ => rfl)
  exact proof

theorem serial_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    {s t : CPU} {e f : List (List Access)} (traceA : Transcript a s e) (traceB : Transcript b t f) : e = f := by
  obtain ⟨entryA,outA,headA,frontA,earlyA,_,finishedA,_,copyReadyA,copyDoneA,_,rfl⟩ := traceA.parts
  obtain ⟨entryB,outB,headB,frontB,earlyB,_,finishedB,_,copyReadyB,copyDoneB,_,rfl⟩ := traceB.parts
  have pc : Image.selector.addr a.cpu = Image.selector.addr b.cpu := by simp [Image.addr,same.pc]
  have abi : PublicFlow selectorRegisters entryA entryB := by
    refine ⟨frontA.ready.pc.trans ((congrArg (·+6#64) pc).trans frontB.ready.pc.symm),?_⟩
    intro r hit
    simp only [selectorRegisters,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero entryA).trans (Crypto.RISCV64.reg_zero entryB).symm
    · exact frontA.ready.link.trans ((congrArg (·+390#64) same.pc).trans frontB.ready.link.symm)
    · exact frontA.ready.stack.trans ((congrArg Layout.work same.layout).trans frontB.ready.stack.symm)
    · exact frontA.ready.first.trans ((congrArg Layout.first same.layout).trans frontB.ready.first.symm)
    · exact frontA.ready.second.trans ((congrArg Layout.second same.layout).trans frontB.ready.second.symm)
    · exact frontA.ready.result.trans ((congrArg (fun l : Layout => l.work+576#64) same.layout).trans frontB.ready.result.symm)
    · exact frontA.ready.work.trans ((congrArg Layout.work same.layout).trans frontB.ready.work.symm)
  have lastPC : (resultCopied outA).pc = (resultCopied outB).pc :=
    copyDoneA.pc.trans ((congrArg (·+416#64) same.pc).trans copyDoneB.pc.symm)
  have lastSP : (resultCopied outA).reg 2#5 = (resultCopied outB).reg 2#5 :=
    copyDoneA.stack.trans ((congrArg Layout.work same.layout).trans copyDoneB.stack.symm)
  rw [front_public a b same earlyA earlyB,selector_public abi,result_copy_public copyReadyA copyReadyB same.pc same.layout,release_public lastPC lastSP]

end Crypto.BlsG1Add.Standard.RISCV64
