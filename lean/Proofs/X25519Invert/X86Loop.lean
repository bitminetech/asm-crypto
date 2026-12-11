import Proofs.X25519Invert.X86Round

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

def runLoop : (i : Nat) → i < 255 → Cpu → Cpu
  | 0, fits, s => runRound s ⟨0, fits⟩
  | n + 1, fits, s => runLoop n (by omega) (runRound s ⟨n + 1, fits⟩)

def loopEvents : (i : Nat) → i < 255 → Cpu → List Event
  | 0, fits, s => roundEvents s ⟨0, fits⟩
  | n + 1, fits, s => roundEvents s ⟨n + 1, fits⟩ ++ loopEvents n (by omega) (runRound s ⟨n + 1, fits⟩)

theorem StackGrants.transport {a : Authority} {s out : Cpu} (grants : StackGrants a s)
    (stack : out.regs.get .rsp = s.regs.get .rsp) (source : out.regs.get .r13 = s.regs.get .r13) : StackGrants a out := by
  cases grants
  constructor <;> simp only [stack, source] <;> assumption

theorem loop_replay {base : Val} {a : Authority} (s : Cpu) (n : Nat) (fits : n < 255)
    (pc : s.rip = base + 0x3e#64) (index : s.regs.get .r12 = BitVec.ofNat 64 n) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s) :
    let out := runLoop n fits s
    LinkedReplay base a s (loopEvents n fits s) out ∧ out.rip = base + 0xab#64 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rbx = s.regs.get .rbx ∧ out.ms = none := by
  induction n generalizing s with
  | zero =>
    have round := round_replay s ⟨0, fits⟩ pc index live code rights tr grants
    exact ⟨round.path, by simpa using round.pc, round.stack, round.destination, round.live⟩
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have round := round_replay s i pc index live code rights tr grants
    have first := round.path
    have counter : (runRound s i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨remaining, done, stack, destination, still⟩ := ih _ (by omega) (by simpa [i] using round.pc) counter round.live
      (first.keeps_images code rights tr) (grants.transport round.stack round.source)
    exact ⟨first.append remaining, done, stack.trans round.stack, destination.trans round.destination, still⟩

end Crypto.X25519.Invert.X86_64
