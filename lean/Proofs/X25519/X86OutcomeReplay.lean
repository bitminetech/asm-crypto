import Proofs.X25519.X86BoundaryResults
import Proofs.X25519.X86LocalControls
import Proofs.X25519.X86LinearPath
import Proofs.X25519.X86ReductionReplay
import Proofs.X25519.X86OutcomeTrace

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte linear dataAccesses operandAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add.X86_64 (resultWords)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded operation_checked operationChecked localAccesses
  DataPermitted writeWord step_mov)

private theorem output_decode :
    checkSetup 1044 computeProbe = true ∧ decodeAt 1061 = some skipOutput ∧
      checkSetup 1063 commitOutput = true := by decide +kernel

private theorem probe_empty (i : Instr) (inProbe : i ∈ computeProbe) (s : Cpu) :
    siteAccesses s i = some [] := by
  simp only [computeProbe, List.mem_cons, List.not_mem_nil, or_false] at inProbe
  rcases inProbe with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem probe_linear : ∀ i ∈ computeProbe, LinearForm i := by
  have check : computeProbe.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
  intro i hit
  obtain ⟨form, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check i hit)
  exact .standard (operation_checked form) h

private theorem commit_linear : ∀ i ∈ commitOutput, LinearForm i := by
  have check : commitOutput.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
  intro i hit
  obtain ⟨form, h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp check i hit)
  exact .standard (operation_checked form) h

private theorem store_step (s : Cpu) (src : GPR) (off : Val) (live : s.ms = none) :
    step (store src off) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbp + off) (s.regs.get src)
      rip := s.rip + 4#64} :=
  store_qword s .rbp off src 4 live

private theorem store_access (s : Cpu) (src : GPR) (off : Val) :
    siteAccesses s (store src off) = some [writeWord (s.regs.get .rbp + off)] := by
  apply observed_site
  simp [store, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    dataAccesses, operandAccess, Ea.addr, Ea.offset, writeWord]

private theorem output_grants {base : Val} (c : Invocation base) (s : Cpu) (live : s.ms = none)
    (pointer : s.regs.get .rbp = c.cpu.regs.get .rdx) :
    OperandGrants c.authority commitOutput s := by
  have grant (t : Cpu) (src : GPR) (off : Nat) (fits : off + 8 ≤ 32)
      (ptr : t.regs.get .rbp = c.cpu.regs.get .rdx) :
      ∃ data, siteAccesses t (store src (BitVec.ofNat 64 off)) = some data ∧
        ∀ e ∈ data, ∀ p, DataByte e p → canonical p = true ∧
          (if e.write then c.authority.writable p else c.authority.readable p) := by
    refine ⟨_, store_access t src _, ?_⟩
    intro e h p byte
    obtain rfl := List.mem_singleton.mp h
    rcases byte with ⟨j, hj, rfl⟩
    change j < 8 at hj
    have inside := caller_region_contains_offset _ c.outputValid (off + j) (by change _ < 32; omega)
    change canonical ((t.regs.get .rbp + BitVec.ofNat 64 off) + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((t.regs.get .rbp + BitVec.ofNat 64 off) + BitVec.ofNat 64 j)
    rw [ptr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.outputAccess _ inside
  let a := step (store .r8 0) s
  let b := step (store .r9 8) a
  let d := step (store .r10 16) b
  have e0 := store_step s .r8 0 live
  have aLive : a.ms = none := (congrArg Cpu.ms e0).trans live
  have e1 := store_step a .r9 8 aLive
  have bLive : b.ms = none := (congrArg Cpu.ms e1).trans aLive
  have e2 := store_step b .r10 16 bLive
  have p0 : a.regs.get .rbp = c.cpu.regs.get .rdx := (congrArg (fun u : Cpu => u.regs.get .rbp) e0).trans pointer
  have p1 : b.regs.get .rbp = c.cpu.regs.get .rdx := (congrArg (fun u : Cpu => u.regs.get .rbp) e1).trans p0
  have p2 : d.regs.get .rbp = c.cpu.regs.get .rdx := (congrArg (fun u : Cpu => u.regs.get .rbp) e2).trans p1
  exact ⟨grant s .r8 0 (by decide) pointer, grant a .r9 8 (by decide) p0,
    grant b .r10 16 (by decide) p1, grant d .r11 24 (by decide) p2,
    ⟨[], rfl, fun _ none => nomatch none⟩, trivial⟩

private theorem probe_public_events (s : Cpu) :
    straightEvents computeProbe s = Crypto.X25519.Mul.X86_64.publicEvents computeProbe s := rfl

private theorem commit_public_events (s : Cpu) :
    straightEvents commitOutput s = Crypto.X25519.Mul.X86_64.publicEvents commitOutput s := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem native_output {base : Val} (call : Invocation base) {s : Cpu}
    (position : s.rip = base + 1044#64) (live : s.ms = none)
    (code : loaded instructions base s) (pointer : s.regs.get .rbp = call.cpu.regs.get .rdx)
    (target : canonical (s.rip + 40#64) = true) :
    NativeReplay base (scopeOf base call.cpu) call.authority s (outputEvents s) (finishOutput s) := by
  let tested := execute computeProbe s
  let path := step skipOutput tested
  obtain ⟨_, _, dst, _, _, memory, awake, pc⟩ := computeProbe_effect s live
  have trace := run_linear (offset := 1044) position (by decide +kernel) output_decode.1 code
    call.images.topRights call.imageScope.main probe_linear (pure_operands probe_empty) awake
  have branchPos : tested.rip = base + BitVec.ofNat 64 1061 := by
    rw [show tested.rip = _ from pc, position, BitVec.add_assoc]
    rfl
  have codeAt : loaded instructions base tested := by
    have h : tested.mem = s.mem := memory
    simpa only [Crypto.Poly1305.X86_64.loaded, h] using code
  have jump := main_pure branchPos output_decode.2.1 codeAt call.images.topRights call.imageScope.main awake
    (operation_checked rfl) rfl
  have pcTarget : canonical (tested.rip + 23#64) = true := by
    rw [show tested.rip = _ from pc, BitVec.add_assoc]
    exact target
  have jumps := skipOutput_effect tested awake pcTarget
  unfold finishOutput outputEvents
  change NativeReplay base _ _ s ((Crypto.X25519.Mul.X86_64.publicEvents computeProbe s ++
    [(tested.rip, skipOutput, [])]) ++ (if tested.flags.zf then [] else _))
      (if tested.flags.zf then path else execute commitOutput path)
  rw [← probe_public_events]
  by_cases zero : tested.flags.zf = true
  · simpa only [if_pos zero, List.append_nil] using trace.append jump
  · have pathEquality : path = tested.setRip (tested.rip + 2) := by dsimp only [path]; rw [jumps, if_neg zero]
    have pathPC : path.rip = base + BitVec.ofNat 64 1063 := by
      rw [pathEquality]
      change tested.rip + 2 = _
      rw [branchPos, BitVec.add_assoc]
      rfl
    have continued : path.ms = none := by rw [pathEquality]; exact awake
    have pathCode : loaded instructions base path := by rw [pathEquality]; exact codeAt
    have address : path.regs.get .rbp = call.cpu.regs.get .rdx := by rw [pathEquality]; exact dst.trans pointer
    have commit := run_linear pathPC (by decide +kernel) output_decode.2.2 pathCode
      call.images.topRights call.imageScope.main commit_linear (output_grants call path continued address)
      (commitOutput_effect path continued).2.2.2.1
    rw [if_neg zero, if_neg zero, ← commit_public_events]
    exact (trace.append jump).append commit

end Crypto.X25519.Ladder.X86_64
