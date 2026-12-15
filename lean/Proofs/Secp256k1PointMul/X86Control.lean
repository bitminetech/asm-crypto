import Proofs.Secp256k1PointMul.X86Replay
import Proofs.Secp256k1PointMul.OtherScalar
import Proofs.X25519.X86SwapMask

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov DataGrants localAccesses dataEvents data_grants_of_events)
open Crypto.X86_64 (DataByte)
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X25519.Ladder.X86_64 (indexCode index_effect copyCount)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)

set_option maxRecDepth 15000
set_option maxHeartbeats 14500000

def scalarOperand : Ea := {base := some .rbp, index := some .rax, scale := .s8}

def loadScalarWord : Instr := ⟨.mov .q (.reg .rax) (.mem scalarOperand), 5⟩

def maskLowBit : Instr := ⟨.bin .and .d (.reg .rax) (.imm 1), 3⟩

def selectorReset : Instr := ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩

def selectEA (off : Val) : Ea := {base := some .rsp, index := some .rcx, scale := .s8, disp := off}

theorem inspect_exact : inspect = indexCode ++ [loadScalarWord, copyCount, shiftByCL] := by decide +kernel

theorem mask_exact : mask = [maskLowBit, maskDec, selectorReset] := by decide +kernel

theorem select_exact :
    select = [⟨.mov .q (.reg .rdx) (.mem (selectEA 0)), 4⟩,
      ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩, ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩,
      ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩, ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩,
      ⟨.mov .q (.mem (selectEA 0)) (.reg .rdx), 4⟩, ⟨.un .inc .d (.reg .rcx), 2⟩,
      ⟨.bin .cmp .d (.reg .rcx) (.imm 12), 3⟩, ⟨.jcc .b (-29#64), 2⟩] := by decide +kernel

theorem latch_exact : latch = [⟨.un .dec .q (.reg .r12), 3⟩, ⟨.jcc .ns (-92#64), 2⟩] := by decide +kernel

theorem local_checked :
    checkFragment 318 inspect = true ∧ checkFragment 336 mask = true ∧
    checkFragment 344 select = true ∧ checkFragment 373 latch = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem divided (i : Fin 256) :
    BitVec.ofNat 64 i.val >>> (6 : Nat) = BitVec.ofNat 64 (i.val / 64) := by
  have fit : i.val < 2 ^ 64 := by have := i.isLt; omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : i.val / 64 < 2 ^ 64)]

theorem scalar_address (s : Cpu) (i : Fin 256) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val) (rip : Val) :
    scalarOperand.addr (execute indexCode s) rip = scalarLimb s i := by
  have regs : (execute indexCode s).regs = s.regs.set .rax (s.regs.get .r12 >>> (6 : Nat)) :=
    congrArg Prod.fst (index_effect s live)
  simp (config := {decide := true}) only [scalarOperand, Ea.addr, Ea.offset, regs, Regs.get_set_ne,
    Regs.get_set_same, Scale.toVal, scalarLimb, if_false]
  rw [counter, divided, BitVec.ofNat_mul]
  change s.regs.get .rbp + BitVec.ofNat 64 (i.val / 64) * 8#64 + 0#64 =
    s.regs.get .rbp + 8#64 * BitVec.ofNat 64 (i.val / 64)
  rw [BitVec.add_zero, BitVec.mul_comm]

private theorem copy_count (s : Cpu) (live : s.ms = none) :
    X86.step copyCount s =
      {s with regs := s.regs.set .rcx ((s.regs.get .r12).setWidth 32 |>.zeroExtend 64), rip := s.rip + 3#64} := by
  simp [copyCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked,
    Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc]
  congr 2
  apply BitVec.eq_of_toNat_eq
  have mask : Size.d.mask.toNat = 2^32 - 1 := rfl
  simp only [BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]
  have fit : (s.regs.get .r12).toNat % 2^32 < 18446744073709551616 := by omega
  simp only [BitVec.toNat_setWidth]
  rw [Nat.mod_mod, Nat.mod_eq_of_lt fit]

structure Inspected (s t : Cpu) (i : Fin 256) : Prop where
  value : (t.regs.get .rax).getLsbD 0 =
    (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .rbp)).value.testBit i.val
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
  let loaded := X86.step loadScalarWord indexed
  let counted := X86.step copyCount loaded
  have regs : indexed.regs = s.regs.set .rax (s.regs.get .r12 >>> (6 : Nat)) := congrArg Prod.fst (index_effect s live)
  have ipc : indexed.rip = s.rip + 7#64 := congrArg (fun p => p.2.1) (index_effect s live)
  have imem : indexed.mem = s.mem := congrArg (fun p => p.2.2.1) (index_effect s live)
  have ilive : indexed.ms = none := congrArg (fun p => p.2.2.2) (index_effect s live)
  have ea : scalarOperand.addr indexed (indexed.rip + 5#64) = scalarLimb s i :=
    scalar_address s i live counter (indexed.rip + 5#64)
  have load : loaded =
      { indexed with
        regs := indexed.regs.set .rax (s.mem.readSize .q (scalarLimb s i))
        rip := indexed.rip + 5#64 } := by
    simp [loaded, loadScalarWord, step, Cpu.stopped, ilive, wellFormed2, Operand.isMem, Operand.locked,
      Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Value.writeView, Value.trunc, ea, address, endAddress, imem, Size.bytes,
      show scalarOperand.lock = false from rfl]
  have loadLive : loaded.ms = none := by rw [load]; exact ilive
  have count := copy_count loaded loadLive
  have clive : counted.ms = none := by rw [show counted = X86.step copyCount loaded from rfl, count]; exact loadLive
  have effect := shift_data counted clive
  rw [inspect_exact, show execute (indexCode ++ [loadScalarWord, copyCount, shiftByCL]) s =
      execute [loadScalarWord, copyCount, shiftByCL] indexed from List.foldl_append]
  change Inspected s (X86.step shiftByCL counted) i
  refine ⟨?_, effect.2.2.1, ?_, ?_, ?_⟩
  · rw [effect.1]
    have limb : counted.regs.get .rax = s.mem.readSize .q (scalarLimb s i) := by
      unfold counted
      rw [count, load]
      simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
    have countNat : (counted.regs.get .rcx).toNat % 64 = i.val % 64 := by
      unfold counted
      have value : (X86.step copyCount loaded).regs.get .rcx =
          ((BitVec.ofNat 64 i.val).setWidth 32).zeroExtend 64 := by
        rw [count, load]
        simp (config := {decide := true}) [regs, Regs.get_set_ne, Regs.get_set_same, counter]
      rw [value]
      have fit : i.val < 2 ^ 32 := by have := i.isLt; omega
      simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
        Nat.mod_eq_of_lt (show i.val < 2 ^ 64 by omega)]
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
  rw [inspect_exact]
  have mem : localAccesses (execute indexCode s) loadScalarWord = some [⟨false, scalarLimb s i, 8⟩] := by
    have addr := scalar_address s i live counter ((execute indexCode s).rip + 5#64)
    change some [(⟨false, scalarOperand.addr (execute indexCode s) ((execute indexCode s).rip + 5#64), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [addr]
  change (localAccesses (execute indexCode s) loadScalarWord).map (fun x => x ++ []) = _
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

theorem inspect_replay {base : Val} {a : Authority} {s : Cpu}
    (w : Work base a s) (pc : s.rip = base + 318#64) (i : Fin 256)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : ∀ p, DataByte ⟨false, scalarLimb s i, 8⟩ p → canonical p = true ∧ a.readable p) :
    LinkedReplay (family base) a s (parentTrace inspect s) (execute inspect s) :=
  fragment_replay local_checked.1 pc (w.code .main) (w.executable .main)
    (inspect_grants s i w.live counter read)
    (inspect_effect s i w.live counter (read _ ⟨0, by change 0 < 8; decide, by simp⟩).1 (read _ ⟨7, by change 7 < 8; decide, rfl⟩).1).live

end Crypto.Secp256k1.PointMul.X86_64
