import Proofs.KzgEvalToCoeff.X86Code
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.EvalToCoeff.X86_64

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

def rootsReady (base : Val) (s : Cpu) : Cpu :=
  let entered := framed s
  {entered with
    regs := ((((entered.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set
      .rdi (s.regs.get .rsi)).set .rsi (s.regs.get .rsi)).set
      .rdi (inputAddress base x86RootsOrderDelta)
    rip := s.rip + 33#64}

def fftReady (p : Profile) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := (((s.regs.set .rdi (s.regs.get .rbx)).set .rsi (inputAddress base p.reversalOrderDelta)).set
      .rdx (s.regs.get .rbp)).set .rcx (inputAddress base x86InverseDelta)
    rip := s.rip + 20#64}

def reversalReady (p : Profile) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := ((s.regs.set .rdi (s.regs.get .rbx)).set
    .rsi (inputAddress base p.reversalOrderDelta)).set .rdx (inputAddress base p.reversalStrideDelta)
    rip := s.rip + 17#64}

theorem prepare_roots_effect (base : Val) (s : Cpu) (pc : s.rip = base) (live : s.ms = none) :
    execute prepareRoots s = rootsReady base s := by
  rw [prepareRoots, execute_append, frame_effect s live]
  have original : (framed s).regs.get .rdi = s.regs.get .rdi := by
    simp [framed, Crypto.HMACSHA256.X86_64.saveSlots, Crypto.HMACSHA256.X86_64.saveRegister,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rsp)]
  have arg1 : (framed s).regs.get .rsi = s.regs.get .rsi := by
    simp [framed, Crypto.HMACSHA256.X86_64.saveSlots, Crypto.HMACSHA256.X86_64.saveRegister,
      Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rsp)]
  change step (inputPointer .rdi x86RootsOrderDelta 26)
    (step (move .rsi .rdi) (step (move .rdi .rbp) (step (move .rbp .rsi) (step (move .rbx .rdi) (framed s))))) = _
  rw [move_effect _ .rbx .rdi (by exact live)]
  rw [move_effect _ .rbp .rsi (by exact live), move_effect _ .rdi .rbp (by exact live)]
  rw [move_effect _ .rsi .rdi (by exact live)]
  rw [input_pointer_effect _ base _ _ _ (by simp only [framed_pc, pc, BitVec.add_assoc]; rfl) (by exact live)]
  simp [rootsReady, original, arg1, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsi ≠ GPR.rbx), framed_pc, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdi ≠ GPR.rbx),
    BitVec.add_assoc]

theorem prepare_reversal_effect (p : Profile) (base : Val) (s : Cpu)
    (pc : s.rip = base + 38#64) (live : s.ms = none) :
    execute (prepareReversal p) s = reversalReady p base s := by
  change step (inputPointer .rdx p.reversalStrideDelta 48)
    (step (inputPointer .rsi p.reversalOrderDelta 41) (step (move .rdi .rbx) s)) = _
  rw [move_effect _ _ _ live]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  rw [input_pointer_effect .rdx base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  simp only [reversalReady, BitVec.add_assoc]
  rfl

theorem prepare_fft_effect (p : Profile) (base : Val) (s : Cpu)
    (pc : s.rip = base + 60#64) (live : s.ms = none) :
    execute (prepareFft p) s = fftReady p base s := by
  change step (inputPointer .rcx x86InverseDelta 73) (step (move .rdx .rbp)
    (step (inputPointer .rsi p.reversalOrderDelta 63) (step (move .rdi .rbx) s))) = _
  rw [move_effect _ _ _ live]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  rw [move_effect _ _ _ (by exact live)]
  rw [input_pointer_effect .rcx base _ _ _ (by simp only [pc, BitVec.add_assoc]; rfl) (by exact live)]
  simp only [fftReady, BitVec.add_assoc, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rdi),
    Regs.get_set_ne _ _ _ _ (by decide : GPR.rbp ≠ GPR.rsi)]
  rfl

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

end Crypto.Kzg.EvalToCoeff.X86_64
