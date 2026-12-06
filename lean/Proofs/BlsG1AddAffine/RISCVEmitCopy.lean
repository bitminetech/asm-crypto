import Proofs.BlsG1AddAffine.RISCVCopyLoop
import Proofs.BlsG1AddAffine.CopyValues

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Access reg_zero reg_put reg_advance pc_advance)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice slice_valid slice_inside)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy copyData copyControl target loopObservations)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsG1Double (pointRegion)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

inductive CopySite where
  | affineXY | affineZ | inverseX | inverseY

def CopySite.start : CopySite → Nat
  | .affineXY => 0x5a
  | .affineZ => 0x72
  | .inverseX => 0x124
  | .inverseY => 0x146

def CopySite.loop : CopySite → Nat
  | .affineXY => 0x60
  | .affineZ => 0x84
  | .inverseX => 0x134
  | .inverseY => 0x158

def CopySite.words : CopySite → Nat
  | .affineXY => 12
  | _ => 6

def CopySite.dest : CopySite → Nat
  | .affineXY | .inverseX => 0
  | .inverseY => 48
  | .affineZ => 96

def CopySite.source (i : CPU) : CopySite → Region
  | .affineXY => inputRegion (layout i) true
  | _ => oneRegion i

def CopySite.setup : CopySite → List Op
  | .affineXY => [scalar (.add 29 0 19) 2, scalar (.add 30 0 9) 2, scalar (.addi 7 0 12) 2]
  | .affineZ => [scalar (.auipc 29 0x9000) 4, scalar (.addi 29 29 0x1f6) 4, scalar (.addi 29 29 56) 4,
      scalar (.addi 30 9 96) 4, scalar (.addi 7 0 6) 2]
  | .inverseX => [scalar (.auipc 29 0x9000) 4, scalar (.addi 29 29 0x144) 4, scalar (.addi 29 29 56) 4,
      scalar (.add 30 0 9) 2, scalar (.addi 7 0 6) 2]
  | .inverseY => [scalar (.auipc 29 0x9000) 4, scalar (.addi 29 29 0x122) 4, scalar (.addi 29 29 56) 4,
      scalar (.addi 30 9 48) 4, scalar (.addi 7 0 6) 2]

private theorem copy_sites (site : CopySite) :
    checkFragment riscvInstructions site.start (aesOps site.setup) = true ∧
    checkFragment riscvInstructions site.loop copyData = true ∧
    checkFragment riscvInstructions (site.loop+8) copyControl = true := by
  cases site <;> decide +kernel

private theorem copied_extent (site : CopySite) (i : CPU) :
    copiedRegion (site.source i).base site.words = site.source i := by
  cases site <;> rfl

private theorem setup_regs (site : CopySite) {i s : CPU}
    (pc : s.pc = i.pc+BitVec.ofNat 64 site.start) (input : site = .affineXY → s.reg 19#5 = (layout i).second)
    (output : s.reg 9#5 = (layout i).destination) :
    let out := execute site.setup s
    out.pc = i.pc+BitVec.ofNat 64 site.loop ∧ out.mem = s.mem ∧
    out.reg 29#5 = (site.source i).base ∧
    out.reg 30#5 = (layout i).destination+BitVec.ofNat 64 site.dest ∧
    out.reg 7#5 = BitVec.ofNat 64 site.words ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = (layout i).destination := by
  cases site <;>
    simp [CopySite.start,CopySite.loop,CopySite.setup,CopySite.words,CopySite.dest,CopySite.source,
      inputRegion,source,oneRegion,poolRegion,slice,execute,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_advance,Crypto.RISCV64.pc_put,show s.reg 0#5 = 0#64 from reg_zero s,
      pc,show CopySite.affineXY = CopySite.affineXY from rfl, input,output,BitVec.add_assoc]

structure CopyReady {base : Addr} (c : Invocation base) (s : CPU) (site : CopySite) : Prop where
  pc : s.pc = c.cpu.pc+BitVec.ofNat 64 site.start
  second : site = .affineXY → s.reg 19#5 = (layout c.cpu).second
  dest : s.reg 9#5 = (layout c.cpu).destination
  placed : Placed c.cpu s
  rights : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true

def copied (site : CopySite) (s : CPU) := runCopy (execute site.setup s) site.words

def copyTrace (site : CopySite) (s : CPU) := observations (aesOps site.setup) s ++ loopObservations (execute site.setup s) site.words

structure CopyDone {base : Addr} (c : Invocation base) (s out : CPU) (site : CopySite) : Prop where
  pc : out.pc = c.cpu.pc+BitVec.ofNat 64 (site.loop+18)
  stack : out.reg 2#5 = s.reg 2#5
  dest : out.reg 9#5 = (layout c.cpu).destination
  mem : out.mem = copyWords s.mem ((layout c.cpu).destination+BitVec.ofNat 64 site.dest) (site.source c.cpu).base site.words
  frame : ∀ p, ¬(slice (pointRegion (layout c.cpu).destination) site.dest (8*site.words)).Contains p →
    out.mem.cells p = s.mem.cells p

theorem copy_path {base : Addr} (c : Invocation base) {s : CPU} {site : CopySite}
    (ready : CopyReady c s site) :
    Path c.cpu s (copyTrace site s) (copied site s) ∧ CopyDone c s (copied site s) site := by
  let start := execute site.setup s
  let src := site.source c.cpu
  let dst := slice (pointRegion (layout c.cpu).destination) site.dest (8*site.words)
  have inValid : src.Valid := by
    cases site
    · exact c.sourceValid true
    all_goals exact c.oneValid
  have fits : site.dest+8*site.words ≤ 144 := by cases site <;> decide
  have outValid : dst.Valid := slice_valid _ _ _ c.outputValid fits (by cases site <;> decide)
  have inside (p : Addr) (hit : dst.Contains p) : (pointRegion (layout c.cpu).destination).Contains p :=
    slice_inside _ _ _ c.outputValid fits (by cases site <;> decide) p hit
  have apart : dst.Disjoint src := by
    intro p hit
    have out := inside p hit.1
    cases site
    · exact c.outputAffine p ⟨out,hit.2⟩
    all_goals exact c.outOne p ⟨out,hit.2⟩
  obtain ⟨pc,mem,first,second,count,sp,output⟩ := setup_regs site ready.pc ready.second ready.dest
  have sourceAddr : copiedRegion (BlsFp12Conjugate.RISCV64.source start) site.words = src := by
    change copiedRegion ((execute site.setup s).reg 29#5) site.words = src
    rw [first]
    exact copied_extent site _
  have destAddr : copiedRegion (target start) site.words = dst := by
    change copiedRegion ((execute site.setup s).reg 30#5) site.words = dst
    rw [second]
    rfl
  have reads : ReadWindow src start.mem := by
    intro n align room
    rw [mem]
    apply ready.rights
    cases site
    · exact c.readSource true n align room
    all_goals exact c.readOne n align room
  have writes : WriteWindow dst start.mem := by
    intro n align room
    rw [mem]
    apply ready.rights
    have addr : dst.base+BitVec.ofNat 64 n = (layout c.cpu).destination+BitVec.ofNat 64 (site.dest+n) := by
      simp [dst,slice,pointRegion,BitVec.ofNat_add,BitVec.add_assoc]
    rw [addr]
    have fit : site.dest+n+8 ≤ 144 := by change n+8 ≤ 8*site.words at room; omega
    have aligned : site.dest % 8 = 0 := by cases site <;> decide
    exact c.writeOutput _ (by omega) fit
  have length : site.words ≤ 18 := by cases site <;> decide
  have positive : 0 < site.words := by cases site <;> decide
  have head := fragment_path ready.placed ready.pc (copy_sites site).1
    (DataGrants.no_memory _ _ (by cases site <;> decide +kernel))
  have suffix := copy_loop_path c (head.keeps_placed ready.placed) pc (copy_sites site).2.1 (copy_sites site).2.2
    positive length count (destAddr.symm ▸ outValid) (sourceAddr.symm ▸ inValid)
    (by rw [destAddr,sourceAddr]; exact apart) (sourceAddr.symm ▸ reads) (destAddr.symm ▸ writes) _ (Nat.le_refl _)
  have effect := copy_prefix_effect start site.words positive length count
    (destAddr.symm ▸ outValid) (sourceAddr.symm ▸ inValid) (.inr (by rw [destAddr,sourceAddr]; exact apart))
    _ (Nat.le_refl _)
  have result : (copied site s).mem =
      copyWords s.mem ((layout c.cpu).destination+BitVec.ofNat 64 site.dest) src.base site.words := by
    rw [copied,effect.memory,mem]
    change copyWords _ ((execute site.setup s).reg 30#5) ((execute site.setup s).reg 29#5) _ = _
    rw [first,second]
  refine ⟨head.append suffix, ⟨?_,effect.stack.trans sp,effect.dstSaved.trans output,result,?_⟩⟩
  · rw [copied,effect.pc,if_pos rfl,pc,BitVec.ofNat_add,BitVec.add_assoc]
  · intro p away
    rw [result]
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _ outValid p away)

end Crypto.BlsG1AddAffine.RISCV64
