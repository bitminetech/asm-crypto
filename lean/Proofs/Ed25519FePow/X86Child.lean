import Proofs.Ed25519FePow.X86Code
import Proofs.Ed25519FeMul.X86Native
import Proofs.Ed25519FeMul.X86Result
import Proofs.X86_64.PlatformFrame

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority Replay loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedCallView SeedCallPlacement machineSeedCall_replays seedCall)
open Crypto.X25519.Mul.X86_64 (SpanOutside stackBase step_move Grants)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.FeMul.X86_64 (argumentPermutation)

def mulArgs (square : Bool) : List Instr := if square then powerSquareArgs else powerProductArgs
def mulArgPC (square : Bool) : Nat := if square then 96 else 138
def mulCallPC (square : Bool) : Nat := if square then 111 else 151
def mulDisp (square : Bool) : Val := BitVec.ofNat 64 multiplierOffset - BitVec.ofNat 64 (mulCallPC square + 5)

def mulSite (square : Bool) (s : Cpu) := execute (mulArgs square) s
def mulEntry (square : Bool) (s : Cpu) := step (seedCall (mulDisp square)) (mulSite square s)
def mulOutput (square : Bool) (s : Cpu) := execute Crypto.Ed25519.FeMul.X86_64.program (mulEntry square s)

def leftOffset (square : Bool) : Val := if square then 32 else 64
def rightOffset (square : Bool) : Val := if square then 32 else 0
def resultOffset (square : Bool) : Val := if square then 64 else 32

private theorem lea_effect (s : Cpu) (dst : GPR) (offset : Val) (live : s.ms = none) :
    step ⟨.lea .q dst {base := some .rsp, disp := offset}, 5⟩ s =
      {s with regs := s.regs.set dst (s.regs.get .rsp + offset), rip := s.rip + 5#64} := by
  rw [step_lea _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Value.writeView_q, Ea.addr, Ea.offset, BitVec.add_comm]

structure Arguments (square : Bool) (s t : Cpu) : Prop where
  left : t.regs.get .rdi = s.regs.get .rsp + leftOffset square
  right : t.regs.get .rsi = s.regs.get .rsp + rightOffset square
  result : t.regs.get .rdx = s.regs.get .rsp + resultOffset square
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none
  pc : t.rip = s.rip + (if square then 15#64 else 13#64)

theorem mulSite_arguments (square : Bool) (s : Cpu) (live : s.ms = none) :
    Arguments square s (mulSite square s) := by
  cases square
  · change Arguments false s (step (Crypto.X25519.MulA24.X86_64.mov .rsi .rsp)
      (step ⟨.lea .q .rdi {base := some .rsp, disp := 64#64}, 5⟩
        (step ⟨.lea .q .rdx {base := some .rsp, disp := 32#64}, 5⟩ s)))
    constructor <;> simp (config := {decide := true}) [lea_effect, step_move, leftOffset, rightOffset, resultOffset, live,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  · change Arguments true s (step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩
      (step ⟨.lea .q .rdi {base := some .rsp, disp := 32#64}, 5⟩
        (step ⟨.lea .q .rdx {base := some .rsp, disp := 64#64}, 5⟩ s)))
    constructor <;> simp (config := {decide := true}) [lea_effect, leftOffset, rightOffset, resultOffset, live,
      Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]

theorem mulSite_frame (square : Bool) (s : Cpu) (live : s.ms = none) :
    (∀ i : Fin 6, (mulSite square s).regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) ∧
    Crypto.X86_64.platformState (mulSite square s) = Crypto.X86_64.platformState s := by
  have ne (i : Fin 6) : Crypto.X86_64.savedReg i ≠ .rdi ∧ Crypto.X86_64.savedReg i ≠ .rsi ∧
      Crypto.X86_64.savedReg i ≠ .rdx := by
    have each : ∀ j : Fin 6, Crypto.X86_64.savedReg j ≠ .rdi ∧ Crypto.X86_64.savedReg j ≠ .rsi ∧
      Crypto.X86_64.savedReg j ≠ .rdx := by decide +kernel
    exact each i
  cases square
  · let t := step (Crypto.X25519.MulA24.X86_64.mov .rsi .rsp)
      (step ⟨.lea .q .rdi {base := some .rsp, disp := 64#64}, 5⟩
        (step ⟨.lea .q .rdx {base := some .rsp, disp := 32#64}, 5⟩ s))
    change (∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s
    dsimp only [t]
    simp only [lea_effect, step_move, live]
    exact ⟨fun i => by rw [Regs.get_set_ne _ _ _ _ (Ne.symm (ne i).2.1), Regs.get_set_ne _ _ _ _ (Ne.symm (ne i).1),
      Regs.get_set_ne _ _ _ _ (Ne.symm (ne i).2.2)], rfl⟩
  · let t := step ⟨.lea .q .rsi {base := some .rsp, disp := 32#64}, 5⟩
      (step ⟨.lea .q .rdi {base := some .rsp, disp := 32#64}, 5⟩
        (step ⟨.lea .q .rdx {base := some .rsp, disp := 64#64}, 5⟩ s))
    change (∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)) ∧ Crypto.X86_64.platformState t = Crypto.X86_64.platformState s
    dsimp only [t]
    simp only [lea_effect, live]
    exact ⟨fun i => by rw [Regs.get_set_ne _ _ _ _ (Ne.symm (ne i).2.1), Regs.get_set_ne _ _ _ _ (Ne.symm (ne i).1),
      Regs.get_set_ne _ _ _ _ (Ne.symm (ne i).2.2)], rfl⟩

theorem mulEntry_replays (square : Bool) (base : Val) (auth : Authority) (s : Cpu)
    (ready : SeedCallPlacement instructions base auth (mulSite square s) (mulCallPC square) (mulDisp square)) :
    MachineSeedCallView powerDecode instructions base auth (mulSite square s) (mulEntry square s) (mulDisp square) := by
  have fits : mulCallPC square < 2 ^ 64 := by cases square <;> decide
  have decode : Crypto.X86_64.FieldReplay.decodeAt powerDecode instructions (mulCallPC square) =
      some (seedCall (mulDisp square)) := by cases square <;> decide +kernel
  exact machineSeedCall_replays _ _ _ _ _ _ _ fits decode ready

structure ChildGrants (auth : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  data : Grants auth (execute argumentPermutation s)
  left : SpanOutside ((execute argumentPermutation s).regs.get .rsi) (stackBase (execute argumentPermutation s))
  right : SpanOutside ((execute argumentPermutation s).regs.get .rdx) (stackBase (execute argumentPermutation s))
  returnCanonical : canonical ((execute argumentPermutation s).mem.readSize .q
    ((execute argumentPermutation s).regs.get .rsp)) = true
  linkOutside : ∀ i : Fin 8, 32 ≤ (((execute argumentPermutation s).regs.get .rsp +
    BitVec.ofNat 64 i.val - (execute argumentPermutation s).regs.get .rdi)).toNat

theorem mulOutput_replays {square : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (ready : SeedCallPlacement instructions base auth (mulSite square s) (mulCallPC square) (mulDisp square))
    (code : loaded Crypto.Ed25519.FeMul.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) (mulEntry square s))
    (text : CodeAuthority Crypto.Ed25519.FeMul.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) auth)
    (grants : ChildGrants auth (mulEntry square s)) :
    let entry := mulEntry square s
    (∃ events, Replay Crypto.Ed25519.FeMul.X86_64.instructions (base + BitVec.ofNat 64 multiplierOffset) auth
      entry Crypto.Ed25519.FeMul.X86_64.program events (mulOutput square s)) ∧
    (mulOutput square s).rip = base + BitVec.ofNat 64 (mulCallPC square + 5) ∧
    (mulOutput square s).regs.get .rsp = (mulSite square s).regs.get .rsp := by
  let entry := mulEntry square s
  have call := mulEntry_replays square base auth s ready
  have pc : entry.rip = base + BitVec.ofNat 64 multiplierOffset := by
    rw [show entry.rip = _ from call.pc, ready.site, BitVec.add_assoc base,
      show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add, BitVec.add_assoc, mulDisp]
    rw [BitVec.add_comm (BitVec.ofNat 64 (mulCallPC square + 5)), BitVec.sub_add_cancel]
  have control := Crypto.Ed25519.FeMul.X86_64.serial_effect entry grants.live grants.left grants.right
    grants.returnCanonical grants.linkOutside
  obtain ⟨memory, stack, status, returned, alive⟩ := control
  have permutation := Crypto.Ed25519.FeMul.X86_64.permutation_facts entry grants.live
  have position : (mulOutput square s).rip = base + BitVec.ofNat 64 (mulCallPC square + 5) := by
    rw [show (mulOutput square s).rip = _ from returned, permutation.1, permutation.2.1]
    rw [show entry.mem.readSize .q (entry.regs.get .rsp) = _ from call.returnWord,
      ready.site, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
  have restored : (mulOutput square s).regs.get .rsp = (mulSite square s).regs.get .rsp := by
    rw [show (mulOutput square s).regs.get .rsp = _ from stack, permutation.2.1]
    rw [show entry.regs.get .rsp = _ from call.stack, BitVec.sub_add_cancel]
  exact ⟨Crypto.Ed25519.FeMul.X86_64.native_trace entry pc grants.live code text grants.data grants.left
    grants.right grants.returnCanonical grants.linkOutside, position, restored⟩

theorem mulOutput_exact {square : Bool} {auth : Authority} {s : Cpu}
    (grants : ChildGrants auth (mulEntry square s)) :
    let entry := mulEntry square s
    (memoryWords (mulOutput square s) (entry.regs.get .rdx)).bytes =
      Crypto.Ed25519.FeMul.reference (memoryWords entry (entry.regs.get .rdi)).bytes
        (memoryWords entry (entry.regs.get .rsi)).bytes ∧ (mulOutput square s).regs.get .rax = 0 :=
  let exactResult := Crypto.Ed25519.FeMul.X86_64.output_exact (mulEntry square s) grants.live
    grants.left grants.right grants.returnCanonical grants.linkOutside
  ⟨exactResult.1, exactResult.2.2⟩

end Crypto.Ed25519.FePow.X86_64
