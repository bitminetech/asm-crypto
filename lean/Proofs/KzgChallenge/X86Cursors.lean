import Proofs.KzgChallenge.X86WorkspacePath

set_option autoImplicit false

namespace Crypto.Kzg.Challenge.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses)
open Crypto.Keccak256 (byteLength)

private theorem chunk_span (image : Image) : byteLength (chunks image) = 184 := by
  cases image <;> decide +kernel

macro "challenge_no_data" c:ident pc:ident off:num len:num live:ident : tactic =>
  `(tactic| refine ⟨$live, ⟨[], rfl, code_byte $c (off := $off) (len := $len) $pc
    (by rw [chunk_span]; decide), by simp⟩, ?_⟩)

set_option maxHeartbeats 1500000 in
theorem commitment_arguments_ready {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (pc : s.rip = base + 122#64) (live : s.ms = none) :
    Ready c.authority s commitmentArguments := by
  change Ready c.authority s [⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩, ⟨.mov .d (.reg .rcx) (.imm 48#64), 5⟩]
  challenge_no_data c pc 122 3 live
  rw [move_q _ _ _ _ live]
  let next : Cpu := {s with regs := s.regs.set .rsi (s.regs.get .r12), rip := s.rip + 3#64 }
  change Ready c.authority next [⟨.mov .d (.reg .rcx) (.imm 48#64), 5⟩]
  have atNext : next.rip = base + BitVec.ofNat 64 125 := by change s.rip + 3#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have running : next.ms = none := live
  challenge_no_data c atNext 125 5 running
  trivial

set_option maxHeartbeats 1500000 in
theorem blob_arguments_ready {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (pc : s.rip = base + 108#64) (live : s.ms = none) :
    Ready c.authority s blobArguments := by
  change Ready c.authority s
    [⟨.lea .q .rdi {base := some .r13, disp := 56#64}, 4⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
     ⟨.mov .d (.reg .rcx) (.imm 131072#64), 5⟩]
  challenge_no_data c pc 108 4 live
  rw [lea_q _ _ _ _ _ live]
  let one : Cpu := {s with regs := s.regs.set .rdi (s.regs.get .r13 + 56#64), rip := s.rip + 4#64 }
  have pcOne : one.rip = base + BitVec.ofNat 64 112 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have liveOne : one.ms = none := live
  change Ready c.authority one [⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩, ⟨.mov .d (.reg .rcx) (.imm 131072#64), 5⟩]
  challenge_no_data c pcOne 112 3 liveOne
  rw [move_q _ _ _ _ liveOne]
  let two : Cpu := {one with regs := one.regs.set .rsi (one.regs.get .rbp), rip := one.rip + 3#64 }
  have pcTwo : two.rip = base + BitVec.ofNat 64 115 := by change one.rip + 3#64 = _; rw [pcOne, BitVec.add_assoc]; rfl
  have liveTwo : two.ms = none := live
  change Ready c.authority two [⟨.mov .d (.reg .rcx) (.imm 131072#64), 5⟩]
  challenge_no_data c pcTwo 115 5 liveTwo
  trivial

theorem callee_arguments_ready {image : Image} {base : Val} (c : Invocation image base) (s : Cpu)
    (hash : Bool) (pc : s.rip = base + BitVec.ofNat 64 (if hash then 132 else 147))
    (live : s.ms = none) :
    Ready c.authority s (if hash then calleeArguments .r13 else digestArguments) := by
  let first := if hash then GPR.rdi else GPR.rsi
  let second := if hash then GPR.rsi else GPR.rdi
  let source := if hash then GPR.r13 else GPR.rbx
  let off := if hash then 132 else 147
  have inst : (if hash then calleeArguments .r13 else digestArguments) =
      [⟨.mov .q (.reg first) (.reg source), 3⟩, ⟨.lea .q second {base := some .r13, disp := 131200#64}, 7⟩] := by
    cases hash <;> rfl
  rw [inst]
  have fits : off + 3 ≤ byteLength (chunks image) := by cases image <;> cases hash <;> decide +kernel
  refine ⟨live, ⟨[], ?_, code_byte c pc fits, by simp⟩, ?_⟩
  · cases hash <;> rfl
  rw [move_q _ _ _ _ live]
  let mid : Cpu := {s with regs := s.regs.set first (s.regs.get source), rip := s.rip + 3#64 }
  change Ready c.authority mid [⟨.lea .q second {base := some .r13, disp := 131200#64}, 7⟩]
  have atMid : mid.rip = base + BitVec.ofNat 64 (off + 3) := by
    change s.rip + 3#64 = _
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have fitsTail : off + 3 + 7 ≤ byteLength (chunks image) := by cases image <;> cases hash <;> decide +kernel
  exact ⟨live, ⟨[], rfl, code_byte c atMid fitsTail, by simp⟩, trivial⟩

end Crypto.Kzg.Challenge.X86_64
