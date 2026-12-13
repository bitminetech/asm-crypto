import Proofs.X86_64.SHADigest
import Proofs.X86_64.SHAOperandTrace

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256

def writeVector (m : Mem) (p : Val) (x : BitVec 128) : Mem :=
  (m.writeSize .q p (x.setWidth 64)).writeSize .q (p + 8) ((x >>> 64).setWidth 64)

def writeDigest (m : Mem) (p : Val) (x y : BitVec 128) : Mem :=
  writeVector (writeVector m p x) (p + 16) y

private theorem read_write64_outside (m : Mem) (p a v : Val)
    (outside : ∀ i, i < 8 → p ≠ a + BitVec.ofNat 64 i) :
    (m.writeSize .q a v).read p = m.read p := by
  apply Crypto.X86_64.counter_frame
  by_contra h
  have inside : (p - a).toNat < 8 := by omega
  apply outside _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem writeVector_frame (m : Mem) (p a : Val) (v : BitVec 128)
    (outside : ∀ i, i < 16 → p ≠ a + BitVec.ofNat 64 i) :
    (writeVector m a v).read p = m.read p := by
  unfold writeVector
  rw [read_write64_outside, read_write64_outside]
  · intro i hi
    exact outside i (by omega)
  · intro i hi
    change p ≠ a + BitVec.ofNat 64 8 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside _ (by omega)

theorem writeDigest_frame (m : Mem) (p a : Val) (x y : BitVec 128)
    (outside : ∀ i, i < 32 → p ≠ a + BitVec.ofNat 64 i) :
    (writeDigest m a x y).read p = m.read p := by
  unfold writeDigest
  rw [writeVector_frame, writeVector_frame]
  · intro i hi
    exact outside i (by omega)
  · intro i hi
    change p ≠ a + BitVec.ofNat 64 16 + BitVec.ofNat 64 i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside _ (by omega)

private def store16 (r : XmmReg) (disp : Val) (len : Nat) : Instr :=
  ⟨.vstore .dqu {base := some .rsi, disp} r, len⟩

private def zeroStatus : Instr := ⟨.mov .d (.reg .rax) (.imm 0), 5⟩
private def restoreSP : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 0x88), 7⟩
private def returnInstr : Instr := ⟨.ret, 1⟩
def digestReturn : List Instr := [store16 .x2 0 4, store16 .x1 16 5, zeroStatus, restoreSP, returnInstr]

private theorem digest_return_decodes :
    decodeAt image 0x3b1 = some (store16 .x2 0 4) ∧
    decodeAt image 0x3b5 = some (store16 .x1 16 5) ∧
    decodeAt image 0x3ba = some zeroStatus ∧ decodeAt image 0x3bf = some restoreSP ∧
    decodeAt image 0x3c6 = some returnInstr := by decide +kernel

private theorem store_step (s : Cpu) (r : XmmReg) (disp : Val) (len : Nat) (ok : s.stopped = false) :
    X86.step (store16 r disp len) s = {s with rip := s.rip + BitVec.ofNat 64 len, mem := writeVector s.mem (s.regs.get .rsi + disp) (s.getXmm r)} := by
  unfold store16 X86.step
  rw [ok]
  change {s with rip := s.rip + BitVec.ofNat 64 len, mem := writeVector s.mem (s.regs.get .rsi + 0#64 + disp) (s.getXmm r)} = _
  rw [BitVec.add_zero]

private theorem zero_status_step (s : Cpu) (ok : s.stopped = false) :
    X86.step zeroStatus s = {s with rip := s.rip + 5, regs := s.regs.set .rax 0} := by
  exact X86.step_mov_reg_imm (s := s) (len := 5) .d .rax 0 (noError s ok)

private theorem restore_sp_step (s : Cpu) (ok : s.stopped = false) :
    X86.step restoreSP s = {s with rip := s.rip + 7, regs := s.regs.set .rsp (s.regs.get .rsp + 0x88), flags := Flags.add .q (s.regs.get .rsp) 0x88 s.flags} := by
  simp [restoreSP, X86.step, ok, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Flags.addResult]

private theorem return_step (s : Cpu) (ok : s.stopped = false)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    X86.step returnInstr s = {s with rip := s.mem.readSize .q (s.regs.get .rsp), regs := s.regs.set .rsp (s.regs.get .rsp + 8)} := by
  exact X86.step_ret_taken (s := s) (len := 1) (noError s ok) target

/-- The two loaded MOVDQU stores write the output and RET pops the original
return slot. All addresses outside the output span keep their bytes. -/
theorem digest_return (base : Val) (s : Cpu) (loaded : ImageLoaded base s) (running : s.stopped = false)
    (rip : s.rip = base + 0x3b1)
    (codeOutside : ∀ k, k < image.size → ∀ j, j < 32 →
      base + BitVec.ofNat 64 k ≠ s.regs.get .rsi + BitVec.ofNat 64 j)
    (returnOutside : ∀ k, k < 8 → ∀ j, j < 32 →
      s.regs.get .rsp + (0x88 : Val) + BitVec.ofNat 64 k ≠ s.regs.get .rsi + BitVec.ofNat 64 j)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 0x88)) = true) :
    ∃ out, LoadedSteps base digestReturn s out ∧ out.stopped = false ∧
      out.rip = s.mem.readSize .q (s.regs.get .rsp + 0x88) ∧
      out.regs = (s.regs.set .rax 0).set .rsp (s.regs.get .rsp + 0x90) ∧
      out.mem = writeDigest s.mem (s.regs.get .rsi) (s.getXmm .x2) (s.getXmm .x1) := by
  let a := X86.step (store16 .x2 0 4) s
  let b := X86.step (store16 .x1 16 5) a
  let c := X86.step zeroStatus b
  let d := X86.step restoreSP c
  have aStep : a = {s with rip := s.rip + 4, mem := writeVector s.mem (s.regs.get .rsi) (s.getXmm .x2)} := by
    have eq := store_step s .x2 0 4 running
    rw [show s.regs.get .rsi + (0 : Val) = s.regs.get .rsi from BitVec.add_zero _] at eq
    exact eq
  have aLive : a.stopped = false := by rw [aStep]; exact running
  have aCode : ImageLoaded base a := by
    intro off within
    rw [aStep]
    exact (writeVector_frame _ _ _ _ (fun j hj => codeOutside off within j (by omega))).trans (loaded off within)
  have aPC : a.rip = base + 0x3b5 := by simp [aStep, rip, BitVec.add_assoc]
  have bStep : b = _ := store_step a .x1 16 5 aLive
  have bMem : b.mem = writeDigest s.mem (s.regs.get .rsi) (s.getXmm .x2) (s.getXmm .x1) := by
    rw [bStep, aStep]
    rfl
  have bLive : b.stopped = false := by rw [bStep]; exact aLive
  have bCode : ImageLoaded base b := by
    intro off within
    rw [bMem]
    exact (writeDigest_frame _ _ _ _ _ (codeOutside off within)).trans (loaded off within)
  have bPC : b.rip = base + 0x3ba := by simp [bStep, aPC, BitVec.add_assoc]
  have cStep : c = _ := zero_status_step b bLive
  have cLive : c.stopped = false := by rw [cStep]; exact bLive
  have cCode : ImageLoaded base c := by intro off within; rw [cStep]; exact bCode off within
  have cPC : c.rip = base + 0x3bf := by simp [cStep, bPC, BitVec.add_assoc]
  have dStep : d = _ := restore_sp_step c cLive
  have dLive : d.stopped = false := by rw [dStep]; exact cLive
  have dCode : ImageLoaded base d := by intro off within; rw [dStep]; exact cCode off within
  have dPC : d.rip = base + 0x3c6 := by simp [dStep, cPC, BitVec.add_assoc]
  have rs : d.regs.get .rsp = s.regs.get .rsp + 0x88 := by
    simp [dStep, cStep, bStep, aStep, Regs.get_set_ne]
  have rdMem : d.mem = b.mem := by rw [dStep, cStep]
  have retAddr : d.mem.readSize .q (d.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp + 0x88) := by
    rw [rs, rdMem, bMem]
    apply Mem.readN_congr _ _ _ 8
    intro k inside
    exact writeDigest_frame _ _ _ _ _ (returnOutside k inside)
  have last := return_step d dLive (by rw [retAddr]; exact target)
  have fa := loadedOne base s (store16 .x2 0 4) 0x3b1 loaded running rip
    (by decide) (by decide) digest_return_decodes.1
  have fb := loadedOne base a (store16 .x1 16 5) 0x3b5 aCode aLive aPC
    (by decide) (by decide) digest_return_decodes.2.1
  have fc := loadedOne base b zeroStatus 0x3ba bCode bLive bPC
    (by decide) (by decide) digest_return_decodes.2.2.1
  have fd := loadedOne base c restoreSP 0x3bf cCode cLive cPC
    (by decide) (by decide) digest_return_decodes.2.2.2.1
  have fe := loadedOne base d returnInstr 0x3c6 dCode dLive dPC
    (by decide) (by decide) digest_return_decodes.2.2.2.2
  refine ⟨_, fa.append (fb.append (fc.append (fd.append fe))), ?_⟩
  rw [last]
  refine ⟨dLive, retAddr, ?_, rdMem.trans bMem⟩
  change d.regs.set .rsp (d.regs.get .rsp + 8) = _
  rw [rs, dStep, cStep, bStep, aStep, Regs.set_set_same]
  simp [BitVec.add_assoc]

private theorem ObservedSteps.single_step {base i s out events}
    (run : ObservedSteps base [i] s out events) : s.stopped = false ∧ X86.step i s = out := by
  cases run with
  | step fetched loaded _ terminal =>
    cases terminal
    exact ObservedSteps.exec_of_loaded fetched loaded

theorem digest_return_data_footprint {base s out events}
    (run : ObservedSteps base digestReturn s out events) :
    BoundedAccesses (Span (s.regs.get .rsp + 0x88) 8) (Span (s.regs.get .rsi) 32) events := by
  change ObservedSteps base ([store16 .x2 0 4] ++ [store16 .x1 16 5] ++
    [zeroStatus] ++ [restoreSP] ++ [returnInstr]) s out events at run
  simp only [List.append_assoc] at run
  obtain ⟨a,sa,more,rfl,first,rest⟩ := run.splitAt
  obtain ⟨b,sb,more,rfl,second,rest⟩ := rest.splitAt
  obtain ⟨c,sc,more,rfl,status,rest⟩ := rest.splitAt
  obtain ⟨d,sd,se,rfl,restore,ret⟩ := rest.splitAt
  obtain ⟨live0,step0⟩ := first.single_step
  obtain ⟨live1,step1⟩ := second.single_step
  obtain ⟨live2,step2⟩ := status.single_step
  obtain ⟨live3,step3⟩ := restore.single_step
  have aReg : a.regs = s.regs := by rw [← step0, store_step _ _ _ _ live0]
  have bReg : b.regs = s.regs := by rw [← step1, store_step _ _ _ _ live1]; exact aReg
  have retSP : d.regs.get .rsp = s.regs.get .rsp + 0x88 := by
    rw [← step3, restore_sp_step _ live3, Regs.get_set_same, ← step2, zero_status_step _ live2,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), bReg]
  refine BoundedAccesses.append (first.bounded_single ?_) (BoundedAccesses.append
    (second.bounded_single ?_) (BoundedAccesses.append (status.bounded_single (by intro v h; cases h))
      (BoundedAccesses.append (restore.bounded_single (by intro v h; cases h)) (ret.bounded_single ?_))))
  · intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j,hj,rfl⟩ := hit
    refine ⟨j,by change j < 16 at hj; omega,?_⟩
    change s.regs.get .rsi + 0#64 + 0#64 + BitVec.ofNat 64 j = _
    simp only [BitVec.add_zero]
  · intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j,hj,rfl⟩ := hit
    refine ⟨16+j,by change j < 16 at hj; omega,?_⟩
    change a.regs.get .rsi + 0#64 + 16#64 + BitVec.ofNat 64 j = _
    rw [aReg,BitVec.add_zero,BitVec.ofNat_add,BitVec.add_assoc]
  · intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j,hj,rfl⟩ := hit
    exact ⟨j,hj,by change d.regs.get .rsp + BitVec.ofNat 64 j = _; rw [retSP]⟩

end Crypto.X86_64.SHA
