import Proofs.BlsG2Add.RISCVDoubling
import Proofs.BlsG2Add.RISCVProjection

set_option autoImplicit false
set_option maxRecDepth 16500
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Double (pointRegion)
open Crypto.AES128CTR.RISCV64 (runDecoded observations DataGrants run_keeps_register)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def doubleCallCode : List Crypto.AES128CTR.RISCV64.Op :=
  aesOps [address 10 (.temporary 0),address 11 (.first 0),
    .core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvDoubleDelta - 454))))]

def enteredDouble (s : CPU) := runDecoded doubleCallCode s

theorem double_call_effect (s : CPU) :
    let t := enteredDouble s
    t.mem = s.mem ∧ t.pc = s.pc+4#64+BitVec.ofInt 64 (riscvDoubleDelta-454) ∧
    t.reg 1#5 = s.pc+8#64 ∧ t.reg 2#5 = s.reg 2#5 ∧
    t.reg 10#5 = s.reg 2#5 ∧ t.reg 11#5 = s.reg 9#5 := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp [enteredDouble,doubleCallCode,aesOps,address,runDecoded,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg_put,reg_advance,pc_put,pc_advance,
    BitVec.add_assoc,zero,CPU.reg,CPU.put,CPU.advance]

private theorem argument_keep (s : CPU) (r : Reg)
    (h : doubleCallCode.all (fun op => op.registerTarget != some r) = true) :
    (enteredDouble s).reg r = s.reg r := by
  apply run_keeps_register
  exact fun op located => bne_iff_ne.mp (List.all_eq_true.mp h op located)

structure DoubleHandoff {base : Addr} (c : Invocation base) (s entry out : CPU) (events : List (List Access)) : Prop where
  callee : AtDouble c entry
  used : ∃ trace sealed, BlsG2Double.RISCV64.Transcript (doubleInvocation c callee) sealed trace ∧
    events = observations doubleCallCode s ++ trace
  point : Doubled c entry out
  ready : AtWrapper c.cpu out 458
  entryMemory : entry.mem = s.mem
  xMask : out.reg 20#5 = s.reg 20#5
  yMask : out.reg 21#5 = s.reg 21#5

theorem handoff_double {base : Addr} (c : Invocation base) {s : CPU}
    (located : AtWrapper c.cpu s 450)
    (canonical : ∀ i, reduced (inputValue (layout c.cpu) s.mem false i)) :
    ∃ out events, Path c.cpu s events out ∧ DoubleHandoff c s (enteredDouble s) out events := by
  let mid := enteredDouble s
  obtain ⟨sameMem,atTarget,ret,stack,dst,src⟩ := double_call_effect s
  have loc : mid.pc = (doubleAnchor c.cpu).pc := by
    change mid.pc = _ at atTarget
    rw [atTarget,located.pc,doubleAnchor]
    simp only [BitVec.add_assoc]
    rfl
  have link : mid.reg 1#5 = c.cpu.pc+458#64 := by
    change mid.reg 1#5 = _ at ret
    rw [ret,located.pc,BitVec.add_assoc]
    rfl
  have even : (mid.reg 1#5).toNat % 2 = 0 := by
    rw [link,BitVec.toNat_add]
    change (c.cpu.pc.toNat + 458) % 2^64 % 2 = 0
    have align := c.placed.even .wrapper
    change c.cpu.pc.toNat % 2 = 0 at align
    omega
  have setup := Path.one located.placed .wrapper entry_and_double.2 located.pc (DataGrants.no_memory _ _ rfl)
  have ready : AtDouble c mid := ⟨loc,even,stack.trans located.stack,dst.trans located.stack,src.trans located.first,
    setup.keeps_placed located.placed,⟨pool_kept c setup located.scope located.pool,
      fun a h => setup.keeps_grant a (located.grants a h)⟩,fun i => by rw [sameMem]; exact canonical i⟩
  obtain ⟨out,trace,sealed,doubled,route,value⟩ := run_double c ready
  have first : out.reg 9#5 = s.reg 9#5 := (value.saved 2).trans (argument_keep s 9#5 (by decide +kernel))
  have second : out.reg 18#5 = s.reg 18#5 := (value.saved 3).trans (argument_keep s 18#5 (by decide +kernel))
  have output : out.reg 19#5 = s.reg 19#5 := (value.saved 4).trans (argument_keep s 19#5 (by decide +kernel))
  have xMask : out.reg 20#5 = s.reg 20#5 := (value.saved 5).trans (argument_keep s 20#5 (by decide +kernel))
  have yMask : out.reg 21#5 = s.reg 21#5 := (value.saved 6).trans (argument_keep s 21#5 (by decide +kernel))
  have moved := setup.append doubled
  have next := adjust_pointer c located moved 458 (value.returned.trans link) first second output
    (value.stack.trans located.stack.symm)
  exact ⟨out,_,moved,⟨ready,⟨trace,sealed,route,rfl⟩,value,next,sameMem,xMask,yMask⟩⟩

end Crypto.BlsG2Add.RISCV64
