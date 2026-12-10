import Proofs.BlsG1InSubgroup.X86WrapperProbe
import Proofs.BlsG1Add.X86StandardScanPath

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (repeatScan scan_facts scan_reduce)
open Crypto.BlsG1Add (xorWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64 (byteView)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def compareHead : List Instr :=
  [⟨.lea .q .rcx (fromReg .rsp 288#64),8⟩,
   ⟨.lea .q .rdx (fromReg .rsp 240#64),8⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]

def compareCode : List Instr := compareHead ++ repeatScan true 6

theorem compare_decoded (adx : Bool) :
    compareCode.foldl (fun (ok,off) op => (ok && decide (wrapperAt adx off = some op), off+op.len))
      (true,301) = (true,421) := by
  cases adx <;> decide +kernel

private theorem compare_head (s : Cpu) (live : s.ms = none) :
    execute compareHead s = {s with
      regs := ((s.regs.set .rcx (s.regs.get .rsp + 288#64)).set .rdx
        (s.regs.get .rsp + 240#64)).set .rax 0
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 18#64 } := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
    (step ⟨.lea .q .rdx (fromReg .rsp 240#64),8⟩ (step ⟨.lea .q .rcx (fromReg .rsp 288#64),8⟩ s)) = _
  rw [lea_reg _ _ _ _ _ live,lea_reg _ _ _ _ _ (by exact live),step_xor_reg_reg .d .rax .rax (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne,Value.writeView,Value.trunc,BitVec.add_assoc]

structure CompareEffect (s t : Cpu) : Prop where
  reduced : t.regs.get .rax =
    (xorWords (readWords (byteView s.mem) (s.regs.get .rsp + 288#64))
      (readWords (byteView s.mem) (s.regs.get .rsp + 240#64))).orReduce
  memory : t.mem = s.mem
  saved (r : GPR) (notAcc : r ≠ .rax) (notLeft : r ≠ .rcx)
    (notRight : r ≠ .rdx) (notWork : r ≠ .r8) : t.regs.get r = s.regs.get r
  live : t.ms = none
  pc : t.rip = s.rip + 120#64

theorem compare_effect (s : Cpu) (live : s.ms = none) : CompareEffect s (execute compareCode s) := by
  rw [compareCode,execute_append]
  let u := execute compareHead s
  have started := compare_head s live
  have uLive : u.ms = none := by rw [show u = _ from started]; exact live
  have empty : u.regs.get .rax = 0#64 := by rw [show u = _ from started]; simp
  have scan := scan_facts true u uLive 6
  refine ⟨?_,?_,?_,scan.live,?_⟩
  · rw [scan.accumulator, scan_reduce true u empty, if_pos rfl, show u = _ from started]
    simp (config := {decide := true}) [Regs.get_set_ne,Regs.get_set_same]
  · rw [scan.memory]
    rw [show u = _ from started]
  · intro r a c d w
    rw [scan.stable r a c d w, show u = _ from started]
    simp [Regs.get_set_ne,Ne.symm a,Ne.symm c,Ne.symm d]
  · rw [scan.pc,show u = _ from started]
    simp [BitVec.add_assoc]

#print axioms compare_decoded
#print axioms compare_effect

end Crypto.BlsG1InSubgroup.X86_64
