import Proofs.BlsG1Uncompress.X86CallerCube

set_option maxRecDepth 24000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def AfterCubeSite.enter (site : AfterCubeSite) (s : Cpu) :=
  step site.call (execute site.args s)

def AfterCubeSite.leftOffset : AfterCubeSite → Val
  | .add => 48#64
  | .sqrt => 144#64
  | .sign => 48#64

def AfterCubeSite.rightAddress (base : Val) (s : Cpu) : AfterCubeSite → Val
  | .add => base + BitVec.ofNat 64 x86FourDelta
  | .sqrt => s.regs.get .rsp + 48#64
  | .sign => s.regs.get .rsp + 192#64

structure AfterCubeEdge (site : AfterCubeSite) (base : Val) (start entry : Cpu) : Prop where
  pc : entry.rip = afterCubeTarget base site
  live : entry.ms = none
  stack : entry.regs.get .rsp = start.regs.get .rsp - 8#64
  memory : entry.mem = start.mem.writeSize .q (start.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (site.site.offset + 5))
  left : entry.regs.get .rdi = start.regs.get .rsp + site.leftOffset
  right : entry.regs.get .rsi = site.rightAddress base start
  rbp : entry.regs.get .rbp = start.regs.get .rbp
  r12 : entry.regs.get .r12 = start.regs.get .r12
  addOut : site = .add → entry.regs.get .rdx = start.regs.get .rsp + 144#64

theorem after_cube_edge {base : Val} (site : AfterCubeSite) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 site.argsOffset)
    (live : s.ms = none) (target : canonical (afterCubeTarget base site) = true) :
    AfterCubeEdge site base s (site.enter s) := by
  obtain ⟨pos, stack, mem, active⟩ := after_cube_args_frame site s pc live
  unfold AfterCubeSite.enter
  rw [after_cube_call_effect _ site pos active target]
  refine ⟨rfl, active, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Regs.get_set_same, stack]
  · rw [stack, mem]
  · simp (config := {decide := true}) only [Regs.get_set_ne]
    cases site
    · exact (add_prepared base s live pc).1
    · exact (sqrt_prepared s live).operandA
    · exact (sign_prepared s live).operandA
  · simp (config := {decide := true}) only [Regs.get_set_ne]
    cases site
    · exact (add_prepared base s live pc).2.1
    · exact (sqrt_prepared s live).operandB
    · exact (sign_prepared s live).operandB
  · simp (config := {decide := true}) only [Regs.get_set_ne]
    cases site
    · exact (add_prepared base s live pc).2.2.2.2.2.2.2.1
    · exact (sqrt_prepared s live).rbp
    · exact (sign_prepared s live).rbp
  · simp (config := {decide := true}) only [Regs.get_set_ne]
    cases site
    · exact (add_prepared base s live pc).2.2.2.2.2.2.2.2
    · exact (sqrt_prepared s live).r12
    · exact (sign_prepared s live).r12
  · intro eq
    subst site
    simpa (config := {decide := true}) only [Regs.get_set_ne] using (add_prepared base s live pc).2.2.1

theorem caller_after_setup {fast : Bool} {base : Val} {rightsA rightsB : Authority}
    {a b s t : Cpu} {events} (site : AfterCubeSite)
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (pathA : LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events s)
    (pathB : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events t)
    (pcA : s.rip = base + BitVec.ofNat 64 site.argsOffset) (pcB : t.rip = base + BitVec.ofNat 64 site.argsOffset)
    (liveA : s.ms = none) (liveB : t.ms = none)
    (spA : s.regs.get .rsp = a.regs.get .rsp - 264#64)
    (spB : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (target : canonical (afterCubeTarget base site) = true) :
    ∃ steps,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a steps (site.enter s) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b steps (site.enter t) ∧
      AfterCubeEdge site base s (site.enter s) ∧ AfterCubeEdge site base t (site.enter t) ∧ steps.length ≤ events.length + 100 := by
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have permitted {caller before : Cpu} {rights : Authority} (res : CallerResources fast base rights caller)
      (pc : before.rip = base + BitVec.ofNat 64 site.argsOffset) (live : before.ms = none)
      (stack : before.regs.get .rsp = caller.regs.get .rsp - 264#64) :
      PermittedAccesses (callerAuthority fast base caller rights) (execute site.args before) site.call
        (callPush (execute site.args before)) := by
    let ready := execute site.args before
    obtain ⟨pos, same, _, _⟩ := after_cube_args_frame site before pc live
    refine ⟨caller_wrapper_fetch res _ _ pos (by cases fast <;> cases site <;> decide +kernel), ?_⟩
    intro access member p hit
    obtain rfl := List.mem_singleton.mp member
    obtain ⟨j, fits, rfl⟩ := hit
    have address : ready.regs.get .rsp - 8#64 = caller.regs.get .rsp - 272#64 := by
      rw [same, stack]
      bv_omega
    change canonical (ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧
      (callerAuthority fast base caller rights).writable (ready.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)
    simp only [address]
    exact caller_write res _ (caller_parser_slot res j fits)
  obtain ⟨_, x, y, count⟩ := after_cube_setup_paired fast site pcA pcB
    (pathA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
    (pathB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB liveA liveB (by rw [spA, spB, sameStack])
    (permitted left pcA liveA spA) (permitted right pcB liveB spB)
  exact ⟨_, pathA.append (wrapper_in_complete x), pathB.append (wrapper_in_complete y),
    after_cube_edge site s pcA liveA target, after_cube_edge site t pcB liveB target, by simp only [List.length_append]; omega⟩

end Crypto.BlsG1Uncompress.X86_64

