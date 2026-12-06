import Proofs.Ed25519PublicKey.X86SHAFinalSeedMemory
import Proofs.SHA512Block.X86SeedFinalPreludeTrace

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority move move_effect loadWord load_word_effect)

private def markerArgs : List Instr :=
  [move .rbx .rdi, move .rbp .rsi, ⟨.lea .q .r12 {base := some .rbx, disp := 72#64}, 4⟩,
   loadWord .rcx .rbx 64#64 4, ⟨.bin .and .q (.reg .rcx) (.imm 127#64), 4⟩]

private def markByte : Instr := ⟨.mov .b bufferIndex (.imm (-128#64)), 5⟩
private def stepMarker : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩

private theorem markerSplit : finalMarkerCode = markerArgs ++ [markByte, stepMarker] := rfl

private structure MarkerArgsView (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 18#64
  count : out.regs.get .rcx = 32#64
  ctx : out.regs.get .rbx = s.regs.get .rdi
  buffer : out.regs.get .r12 = s.regs.get .rdi + 72#64
  outPtr : out.regs.get .rbp = s.regs.get .rsi
  stack : out.regs.get .rsp = s.regs.get .rsp
  mem : out.mem = s.mem

set_option maxRecDepth 8192 in
private theorem markerArgs_effect (s : Cpu) (live : s.ms = none) (count : finalMarkerCount s = 32#64) :
    MarkerArgsView s (run markerArgs s) := by
  unfold finalMarkerCount at count
  simp only [markerArgs, run, List.foldl_cons, List.foldl_nil]
  rw [move_effect s .rbx .rdi live, move_effect _ .rbp .rsi (by exact live)]
  rw [step_lea .q .r12 {base := some .rbx, disp := 72#64} (by exact live) rfl]
  rw [load_word_effect _ .rcx .rbx 64#64 4 (by exact live)]
  rw [step_and_reg_op .q .rcx false (.imm 127#64) (by exact live) rfl]
  constructor <;>
    simp (config := {decide := true}) [Cpu.getReg, Cpu.readOperand, Cpu.setReg, Value.writeView_q, Value.trunc_q,
      Ea.addr, Ea.offset, Scale.toVal, Regs.get_set_same, Regs.get_set_ne, count, BitVec.add_assoc, live]

structure SHAFinalMarkerView (s out : Cpu) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + 26#64
  count : out.regs.get .rcx = 33#64
  ctx : out.regs.get .rbx = s.regs.get .rdi
  buffer : out.regs.get .r12 = s.regs.get .rdi + 72#64
  outPtr : out.regs.get .rbp = s.regs.get .rsi
  stack : out.regs.get .rsp = s.regs.get .rsp
  mem : out.mem = s.mem.write (s.regs.get .rdi + 104#64) 128#8

set_option maxRecDepth 8192 in
theorem seedFinalMarker_effect (s : Cpu) (live : s.ms = none) (count : finalMarkerCount s = 32#64) :
    SHAFinalMarkerView s (run finalMarkerCode s) := by
  let args := run markerArgs s
  let marker := step markByte args
  have view : MarkerArgsView s args := markerArgs_effect s live count
  have write : marker = { args with
      rip := args.rip + 5#64
      mem := s.mem.write (s.regs.get .rdi + 104#64) 128#8 } := by
    simp (config := {decide := true}) [marker, markByte, bufferIndex, step, Cpu.stopped, view.live,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Value.trunc, Size.mask, Ea.addr, Ea.offset, Scale.toVal, Mem.writeSize, Mem.writeN,
      view.mem, view.buffer, view.count, BitVec.add_assoc]
  have after : run finalMarkerCode s = step stepMarker marker := by
    rw [markerSplit, run, List.foldl_append]
    rfl
  have ready : marker.ms = none := by rw [write]; exact view.live
  rw [after]
  constructor <;>
    simp (config := {decide := true}) [stepMarker, step, Cpu.stopped, ready, Cpu.readOperand, Cpu.writeOperand,
      Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Value.writeView_q, Value.trunc_q, Flags.addResult,
      write, view.live, view.pc, view.count, view.ctx, view.buffer, view.outPtr, view.stack,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

structure SHAFinalMarkerMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + 14#64
  live : s.ms = none
  count : finalMarkerCount s = 32#64
  read : ∀ j < 8, canonical (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j)
  write : canonical (s.regs.get .rdi + 104#64) = true ∧ auth.writable (s.regs.get .rdi + 104#64)

set_option maxRecDepth 8192 in
theorem seedFinalMarker_fromMemory {base auth s} (entry : SHAFinalMarkerMemory base auth s) :
    FinalAccess base auth s finalMarkerCode := by
  have grants : observedDataGrants auth finalMarkerCode s := by
    apply fragmentDataGrants_fromObservations
    · intro i member u
      simp only [finalMarkerCode, List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro event present a access p byte
      have listed : a ∈ (blockObservation finalMarkerCode s).flatMap (fun e => e.2.2) :=
        List.mem_flatMap.mpr ⟨event, present, access⟩
      rw [marker_observed s entry.live entry.count] at listed
      change a ∈ [⟨false, s.regs.get .rdi + 64#64, 8⟩, ⟨true, s.regs.get .rdi + 104#64, 1⟩] at listed
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at listed
      obtain ⟨j, fit, addr⟩ := byte
      subst p
      rcases listed with rfl | rfl
      · exact entry.read j fit
      · change j < 1 at fit
        have zero : j = 0 := by omega
        subst j
        simpa using entry.write
  exact fragmentPlacement_fromText (off := 14) (by decide +kernel) entry.pc entry.text entry.code grants
    (seedFinalMarker_effect s entry.live entry.count).live

end Crypto.Ed25519.PublicKey.X86_64
