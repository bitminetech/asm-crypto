import Proofs.BlsG1Mul.X86ADXMask
import Proofs.P256PointMul.X86Control

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov DataGrants dataEvents localAccesses data_grants_of_events CodeAuthority)
open Crypto.X86_64 (DataByte)
open Crypto.Baseline (Authority)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)
open Crypto.P256.ModMul.X86_64 (readLimbs)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def copyIndex : Instr := ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
def wordIndex : Instr := ⟨.shift .shr .q (.reg .rcx) (.imm8 6), 4⟩
def scalarOperand : Ea := {base := some .r13, index := some .rcx, scale := .s8}
def loadScalar : Instr := ⟨.mov .q (.reg .rax) (.mem scalarOperand), 5⟩
def copyCount : Instr := ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
def indexCode : List Instr := [copyIndex,wordIndex]
def inspect : List Instr := indexCode ++ [loadScalar,copyCount,shiftByCL]
def scalarLimb (s : Cpu) (i : Fin 256) := s.regs.get .r13 + BitVec.ofNat 64 (8*(i.val/64))

theorem inspect_image : (prep.drop 42).take 5 = inspect := by decide +kernel

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs,s.rip,s.mem,s.ms)
@[local simp] private theorem qMask (word : Val) : word &&& Size.q.mask = word := BitVec.and_allOnes

private theorem index_copy (s : Cpu) (live : s.ms = none) :
    view (step copyIndex s) = (s.regs.set .rcx (s.regs.get .r12),s.rip+3#64,s.mem,none) := by
  simp [view,copyIndex,step_mov,live,wellFormed2,Operand.isMem,Operand.locked,Op.lockIllegal,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Value.writeView,Value.trunc]

private theorem index_shift (s : Cpu) (live : s.ms = none) :
    view (step wordIndex s) =
      (s.regs.set .rcx (s.regs.get .rcx >>> (6 : Nat)),s.rip+4#64,s.mem,none) := by
  simp (config := {decide := true}) [view,wordIndex,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
    Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc]

theorem index_effect (s : Cpu) (live : s.ms = none) :
    view (execute indexCode s) =
      (s.regs.set .rcx (s.regs.get .r12 >>> (6 : Nat)),s.rip+7#64,s.mem,none) := by
  let copy := step copyIndex s
  have fields := index_copy s live
  have regs : copy.regs = _ := congrArg Prod.fst fields
  have pc : copy.rip = _ := congrArg (fun q => q.2.1) fields
  have mem : copy.mem = _ := congrArg (fun q => q.2.2.1) fields
  change view (step wordIndex copy) = _
  rw [index_shift _ (congrArg (fun q => q.2.2.2) fields),regs,pc,mem,
    Regs.get_set_same,Regs.set_set_same,BitVec.add_assoc]
  rfl

private theorem divided (i : Fin 256) :
    BitVec.ofNat 64 i.val >>> (6 : Nat) = BitVec.ofNat 64 (i.val/64) := by
  have fit : i.val < 2^64 := by have := i.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : i.val/64 < 2^64)]

theorem scalar_address (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) (rip : Val) :
    scalarOperand.addr (execute indexCode s) rip = scalarLimb s i := by
  have regs : (execute indexCode s).regs = _ := congrArg Prod.fst (index_effect s live)
  simp (config := {decide := true}) only [scalarOperand,Ea.addr,Ea.offset,regs,Regs.get_set_ne,
    Regs.get_set_same,Scale.toVal,scalarLimb,if_false]
  rw [counter,divided,BitVec.ofNat_mul]
  change s.regs.get .r13 + BitVec.ofNat 64 (i.val/64)*8#64+0#64 =
    s.regs.get .r13 + 8#64*BitVec.ofNat 64 (i.val/64)
  rw [BitVec.add_zero,BitVec.mul_comm]

theorem scalar_input_bit (s : Cpu) (i : Fin 256) :
    (s.mem.readSize .q (scalarLimb s i)).getLsbD (i.val%64) =
      (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val := by
  have limb : s.mem.readSize .q (scalarLimb s i) =
      Crypto.P256.ModPow.limbAt (readLimbs s.mem (s.regs.get .r13)) (i.val/64) := by
    have bound : i.val/64 ≤ 3 := by have := i.isLt; omega
    interval_cases k : i.val/64 <;> simp [scalarLimb,readLimbs,Crypto.P256.ModPow.limbAt,k]
  rw [limb]
  exact Crypto.P256.PointMul.scalar_limb_bit _ i

private theorem copy_count (s : Cpu) (live : s.ms = none) :
    X86.step copyCount s = {s with regs := s.regs.set .rcx (s.regs.get .r12), rip := s.rip + 3#64} := by
  simp [copyCount,step_mov,live,wellFormed2,Operand.isMem,Operand.locked,Op.lockIllegal,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Value.writeView,Value.trunc]

structure Inspected (s t : Cpu) (i : Fin 256) : Prop where
  value : (t.regs.get .rax).getLsbD 0 =
    (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .r13)).value.testBit i.val
  live : t.ms = none
  memory : t.mem = s.mem
  pc : t.rip = s.rip + 18#64
  keeps : ∀ r, r ≠ .rax → r ≠ .rcx → t.regs.get r = s.regs.get r

theorem inspect_effect (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (address : canonical (scalarLimb s i) = true)
    (endAddress : canonical (scalarLimb s i + 7#64) = true) :
    Inspected s (execute inspect s) i := by
  let indexed := execute indexCode s
  let loaded := X86.step loadScalar indexed
  let counted := X86.step copyCount loaded
  have regs : indexed.regs = s.regs.set .rcx (s.regs.get .r12 >>> (6 : Nat)) := congrArg Prod.fst (index_effect s live)
  have ipc : indexed.rip = s.rip + 7#64 := congrArg (fun p => p.2.1) (index_effect s live)
  have imem : indexed.mem = s.mem := congrArg (fun p => p.2.2.1) (index_effect s live)
  have ilive : indexed.ms = none := congrArg (fun p => p.2.2.2) (index_effect s live)
  have ea : scalarOperand.addr indexed (indexed.rip + 5#64) = scalarLimb s i :=
    scalar_address s i live counter (indexed.rip + 5#64)
  have load : loaded =
      { indexed with
        regs := indexed.regs.set .rax (s.mem.readSize .q (scalarLimb s i))
        rip := indexed.rip + 5#64 } := by
    simp [loaded, loadScalar, step, Cpu.stopped, ilive, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView, Value.trunc, ea, address, endAddress, imem, Size.bytes,
      show scalarOperand.lock = false from rfl]
  have loadLive : loaded.ms = none := by rw [load]; exact ilive
  have count := copy_count loaded loadLive
  have clive : counted.ms = none := by rw [show counted = X86.step copyCount loaded from rfl, count]; exact loadLive
  have effect := shift_data counted clive
  rw [show inspect = indexCode ++ [loadScalar,copyCount,shiftByCL] from rfl, show execute (indexCode ++ [loadScalar, copyCount, shiftByCL]) s =
      execute [loadScalar, copyCount, shiftByCL] indexed from List.foldl_append]
  change Inspected s (X86.step shiftByCL counted) i
  refine ⟨?_, effect.2.2.1, ?_, ?_, ?_⟩
  · rw [effect.1]
    have limb : counted.regs.get .rax = s.mem.readSize .q (scalarLimb s i) := by
      unfold counted
      rw [count, load]
      simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
    have countNat : (counted.regs.get .rcx).toNat % 64 = i.val % 64 := by
      unfold counted
      rw [count, load]
      simp (config := {decide := true}) [regs, Regs.get_set_ne, Regs.get_set_same, counter,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i.val < 2^64 by have := i.isLt; omega)]
    rw [limb, countNat, BitVec.getLsbD_ushiftRight, Nat.add_zero]
    exact scalar_input_bit s i
  · rw [effect.2.2.2]
    unfold counted
    rw [count, load]
    exact imem
  · rw [effect.2.1]
    unfold counted
    rw [count, load]
    change indexed.rip + 5#64 + 3#64 + 3#64 = _
    rw [ipc]
    bv_omega
  · intro r h₁ h₂
    have same : (X86.step shiftByCL counted).regs.get r = counted.regs.get r := by
      unfold shiftByCL
      simp (config := {decide := true}) [step, Cpu.stopped, clive, Op.lockIllegal,
        Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
        Cpu.undefBit, Value.writeView, Value.trunc, Regs.get_set_ne, h₁]
      split <;> simp [Regs.get_set_ne, h₁, Ne.symm h₁]
    rw [same]
    unfold counted
    rw [count, load]
    simp [regs, Regs.get_set_ne, h₁, h₂, Ne.symm h₁, Ne.symm h₂]



theorem inspect_data (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    dataEvents inspect s = some [⟨false, scalarLimb s i, 8⟩] := by
  rw [show inspect = indexCode ++ [loadScalar,copyCount,shiftByCL] from rfl]
  have mem : localAccesses (execute indexCode s) loadScalar = some [⟨false, scalarLimb s i, 8⟩] := by
    have addr := scalar_address s i live counter ((execute indexCode s).rip + 5#64)
    change some [(⟨false, scalarOperand.addr (execute indexCode s) ((execute indexCode s).rip + 5#64), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [addr]
  change (localAccesses (execute indexCode s) loadScalar).map (fun x => x ++ []) = _
  rw [mem]
  rfl

theorem inspect_grants {a : Authority} (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : ∀ p, DataByte ⟨false, scalarLimb s i, 8⟩ p → canonical p = true ∧ a.readable p) :
    DataGrants a inspect s := by
  apply data_grants_of_events (inspect_data s i live counter)
  intro event present p hit
  obtain rfl := List.mem_singleton.mp present
  exact read p hit


theorem inspect_checked : checkFragment 387 inspect = true ∧ checkFragment 405 maskInstructions = true := by
  decide +kernel

theorem inspect_replay {base : Val} {auth : Authority} {s : Cpu} (i : Fin 256)
    (pc : s.rip = base + 387#64) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (read : ∀ p, DataByte ⟨false,scalarLimb s i,8⟩ p → canonical p = true ∧ auth.readable p) :
    Crypto.X86_64.Linked.LinkedReplay (family base) auth s (parentTrace inspect s) (execute inspect s) ∧
      Inspected s (execute inspect s) i := by
  have effect := inspect_effect s i live counter
    (read _ ⟨0,by change 0 < 8; decide,by simp⟩).1
    (read _ ⟨7,by change 7 < 8; decide,rfl⟩).1
  exact ⟨fragment_replay inspect_checked.1 pc code authority (inspect_grants s i live counter read) effect.live,effect⟩

theorem mask_replay {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 405#64) (live : s.ms = none)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth) :
    Crypto.X86_64.Linked.LinkedReplay (family base) auth s (parentTrace maskInstructions s) (execute maskInstructions s) := by
  apply fragment_replay inspect_checked.2 pc code authority
  · unfold maskInstructions
    exact ⟨⟨[],rfl,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨[],rfl,fun _ h => (List.not_mem_nil h).elim⟩,
      ⟨[],rfl,fun _ h => (List.not_mem_nil h).elim⟩,trivial⟩
  · exact (mask_effect s live).2.2.2.2.1

structure BitPrepared (s out : Cpu) (i : Fin 256) : Prop where
  mask : out.regs.get .rax =
    (if (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val then -1#64 else 0#64)
  cursor : out.regs.get .r8 = 0#64
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 28#64
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  point : out.regs.get .rbp = s.regs.get .rbp
  scalar : out.regs.get .r13 = s.regs.get .r13
  counter : out.regs.get .r12 = s.regs.get .r12

theorem prepare_bit_replay {base : Val} {auth : Authority} {s : Cpu} (i : Fin 256)
    (pc : s.rip = base + 387#64) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (read : ∀ p, DataByte ⟨false,scalarLimb s i,8⟩ p → canonical p = true ∧ auth.readable p) :
    Crypto.X86_64.Linked.LinkedReplay (family base) auth s
      (parentTrace inspect s ++ parentTrace maskInstructions (execute inspect s))
      (execute maskInstructions (execute inspect s)) ∧
    BitPrepared s (execute maskInstructions (execute inspect s)) i := by
  let mid := execute inspect s
  let out := execute maskInstructions mid
  obtain ⟨first,inspected⟩ := inspect_replay i pc live counter code authority read
  have nextPC : mid.rip = base + 405#64 := by rw [inspected.pc,pc]; bv_omega
  have nextCode := first.keeps_code ⟨authority.code,authority.separate⟩ code
  have second := mask_replay nextPC inspected.live nextCode authority
  have effect := mask_effect mid inspected.live
  have keep (r : GPR) (a : r ≠ .rax) (b : r ≠ .rcx) (c : r ≠ .r8) :
      out.regs.get r = s.regs.get r :=
    (effect.2.2.2.2.2 r a c).trans (inspected.keeps r a b)
  refine ⟨first.append second,⟨?_,effect.2.1,effect.2.2.1.trans inspected.memory,?_,effect.2.2.2.2.1,
    keep .rsp (by decide) (by decide) (by decide),keep .rbp (by decide) (by decide) (by decide),
    keep .r13 (by decide) (by decide) (by decide),keep .r12 (by decide) (by decide) (by decide)⟩⟩
  · rw [effect.1,inspected.value]
  · rw [effect.2.2.2.1,inspected.pc]
    bv_omega

#print axioms prepare_bit_replay

#print axioms inspect_replay
#print axioms mask_replay

#print axioms inspect_effect

#print axioms scalar_address
#print axioms scalar_input_bit
end Crypto.BlsG1Mul.Standard.X86_64.ADX
