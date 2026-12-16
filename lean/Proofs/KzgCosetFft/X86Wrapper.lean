import Proofs.KzgCosetFft.X86Code
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 600000
set_option maxHeartbeats 600000

namespace Crypto.Kzg.CosetFft.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

theorem input_pointer_effect (r : GPR) (base : Val) (delta : Int) (site : Nat) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site) (live : s.ms = none) :
    step (inputPointer r delta site) s =
      {s with
    regs := s.regs.set r (inputAddress base delta), rip := s.rip + 7#64} := by
  unfold inputPointer
  rw [step_lea _ _ _ live rfl]
  have value : (BitVec.ofNat 64 site + 7#64) + BitVec.ofInt 64 (delta - site - 7) =
      BitVec.ofInt 64 delta := by
    rw [← BitVec.ofInt_natCast]
    change (BitVec.ofInt 64 (site : Int) + BitVec.ofInt 64 7) + _ = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    omega
  simp [Ea.addr, Ea.offset, Value.writeView_q, pc, BitVec.add_assoc]
  rw [← BitVec.add_assoc (BitVec.ofNat 64 site), value]
  rfl


def saved (s : Cpu) : Cpu :=
  let m := framed s
  {m with
    regs := (((m.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12
      (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)
    rip := s.rip + 26#64}

def savesCode := Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
  [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx]
def readFlag : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
def testFlag : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩

theorem save_args (s : Cpu) (live : s.ms = none) :
    execute [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx] s =
      {s with
        regs := (((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12
          (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)
        rip := s.rip + 12#64} := by
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rbx .rdi (by exact live),move_effect _ .rbp .rsi (by exact live),
      move_effect _ .r12 .rdx (by exact live),move_effect _ .r13 .rcx (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne,BitVec.add_assoc]

theorem framed_arg (s : Cpu) (r : GPR) (hr : r ≠ .rsp) : (framed s).regs.get r = s.regs.get r := by
  simp [framed, Crypto.HMACSHA256.X86_64.saveSlots, Crypto.HMACSHA256.X86_64.saveRegister]
  exact Regs.get_set_ne _ _ _ _ (Ne.symm hr)

theorem setup (s : Cpu) (live : s.ms = none) : execute savesCode s = saved s := by
  have active : (framed s).ms = none := live
  rw [savesCode,execute_append,frame_effect s live,save_args _ active]
  simp (config := {decide := true}) [saved,framed_arg,framed_pc,BitVec.add_assoc]

def tested (s : Cpu) (inv : Bool) : Cpu :=
  let v := if inv then 1#64 else 0#64
  step testFlag {s with regs := s.regs.set .rax v, rip := s.rip + 3#64}

def dispatched (s : Cpu) (inv : Bool) : Cpu :=
  {tested (saved s) inv with rip := s.rip + (if inv then 65#64 else 34#64)}

theorem dispatch_effect (s : Cpu) (inv : Bool) (live : s.ms = none)
    (flag : (framed s).mem.readSize .q (s.regs.get .rcx) = if inv then 1#64 else 0#64)
    (target : canonical (s.rip + 65#64) = true) :
    execute (enterCode ++ [branch]) s = dispatched s inv := by
  have code : enterCode = savesCode ++ [readFlag,testFlag] := rfl
  rw [code,List.append_assoc,execute_append,setup s live]
  have arg : (saved s).regs.get .rcx = s.regs.get .rcx := by
    simp (config := {decide := true}) [saved,framed,Crypto.HMACSHA256.X86_64.saveSlots,
      Crypto.HMACSHA256.X86_64.saveRegister,Regs.get_set_ne]
  have mem : (saved s).mem = (framed s).mem := rfl
  have pc : (saved s).rip = s.rip + 26#64 := rfl
  have ready : (saved s).ms = none := by
    change (framed s).ms = none
    exact live
  simp only [execute,List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,readFlag,testFlag,branch]
  rw [step_mov_reg_mem _ _ _ ready rfl,step_test_reg_reg _ _ _ (by exact ready),
    step_jcc _ _ (by exact ready) (fun _ => by
      change canonical ((saved s).rip + 3#64 + 3#64 + 2#64 + 31#64) = true
      simpa only [pc,BitVec.add_assoc] using target)]
  unfold dispatched tested testFlag
  rw [step_test_reg_reg _ _ _ (by exact ready)]
  cases inv <;> simp (config := {decide := true}) [ready,arg,mem,pc,flag,Cpu.getReg,Cc.eval,Flags.logic,
      Flags.fromResult,Value.trunc_q,Value.writeView_q,Ea.addr,Ea.offset,BitVec.add_assoc]

def firstShiftReady (base : Val) (s : Cpu) := {s with regs := s.regs.set .rdx (inputAddress base x86ForwardFactor), rip := base + 41#64}

theorem firstShift_effect (base : Val) (s : Cpu) (pc : s.rip = base + 34#64) (live : s.ms = none) :
    execute firstShift s = firstShiftReady base s := by
  simp only [firstShift,execute,List.foldl_cons,List.foldl_nil]
  rw [input_pointer_effect _ base _ _ _ (by simp only [pc,BitVec.add_assoc] <;> rfl) (by exact live)]
  simp (config := {decide := true}) [firstShiftReady,pc,Regs.get_set_ne,BitVec.add_assoc]

def secondFftReady (base : Val) (s : Cpu) := {s with regs := (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set .rdx (s.regs.get .r12)).set .rcx (s.regs.get .r13), rip := base + 58#64}

theorem secondFft_effect (base : Val) (s : Cpu) (pc : s.rip = base + 46#64) (live : s.ms = none) :
    execute secondFft s = secondFftReady base s := by
  simp only [secondFft,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [move_effect _ .rsi .rbp (by exact live)]
  rw [move_effect _ .rdx .r12 (by exact live)]
  rw [move_effect _ .rcx .r13 (by exact live)]
  simp (config := {decide := true}) [secondFftReady,pc,Regs.get_set_ne,BitVec.add_assoc]

def secondShiftReady (base : Val) (s : Cpu) := {s with regs := ((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .rbp)).set .rdx (inputAddress base x86InverseFactor), rip := base + 83#64}

theorem secondShift_effect (base : Val) (s : Cpu) (pc : s.rip = base + 70#64) (live : s.ms = none) :
    execute secondShift s = secondShiftReady base s := by
  simp only [secondShift,execute,List.foldl_cons,List.foldl_nil]
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [move_effect _ .rsi .rbp (by exact live)]
  rw [input_pointer_effect _ base _ _ _ (by simp only [pc,BitVec.add_assoc] <;> rfl) (by exact live)]
  simp (config := {decide := true}) [secondShiftReady,pc,Regs.get_set_ne,BitVec.add_assoc]
theorem call_effect (delta : Int) (site : Nat) (base : Val) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site) (live : s.ms = none)
    (target : canonical (inputAddress base delta) = true) :
    step (nearCall delta site) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.rip + 5#64)
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := inputAddress base delta} := by
  have offset : (BitVec.ofNat 64 site + 5#64) + BitVec.ofInt 64 (delta - site - 5) =
      BitVec.ofInt 64 delta := by
    rw [← BitVec.ofInt_natCast]
    change (BitVec.ofInt 64 (site : Int) + BitVec.ofInt 64 5) + _ = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    omega
  have address : s.rip + 5#64 + BitVec.ofInt 64 (delta - site - 5) = inputAddress base delta := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 site), offset]
    rfl
  unfold nearCall
  rw [step_call_rel _ live (by rw [address]; exact target), address]
  rfl


end Crypto.Kzg.CosetFft.X86_64
