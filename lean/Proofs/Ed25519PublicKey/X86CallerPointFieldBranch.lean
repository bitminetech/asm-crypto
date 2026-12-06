import Proofs.Ed25519PublicKey.X86CallerFieldAdmission

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation PointCall DataArg)
open Crypto.SHA512Block.X86_64 (SeedCallPlacement machineSeedCall_replays)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

def pointCallArgsOffset (op : PointOperation) (i : Fin (pointCallList op).length) : Nat :=
  callSite op i - ((pointArgs (callAt op i)).map Instr.len).sum

private theorem pointArgCheck (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length,
      checkedFragment Crypto.SHA512Block.X86_64.seedDecode (pointImage op) (pointCallArgsOffset op i)
        (pointArgs (callAt op i)) = true ∧
      pointCallArgsOffset op i + ((pointArgs (callAt op i)).map Instr.len).sum = callSite op i ∧
      callSite op i + 5 < Crypto.Keccak256.byteLength (pointImage op) := by
  cases op <;> decide +kernel

private theorem pointArgs_noData (auth : Authority) (call : PointCall) (s : Cpu) :
    observedDataGrants auth (pointArgs call) s := by
  have none (arg : DataArg) (r : GPR) (u : Cpu) :
      Crypto.BlsFpNeg.X86_64.localAccesses u (prepareAddress arg r) = some [] := by
    cases arg <;> unfold prepareAddress <;> split <;> rfl
  let a := step (prepareAddress call.destination .rdi) s
  let b := step (prepareAddress call.left .rsi) a
  have last : Crypto.BlsFpNeg.X86_64.localAccesses b (rightMove call) = some [] := by
    cases h : call.right
    · rw [rightMove, h]
      exact none _ _ _
    · rw [rightMove, h]
      rfl
  change observedDataGrants auth
    [prepareAddress call.destination .rdi, prepareAddress call.left .rsi, rightMove call] s
  exact ⟨⟨[], none _ _ _, by simp⟩, ⟨[], none _ _ _, by simp⟩, ⟨[], last, by simp⟩, trivial⟩

private theorem pointArgs_live (call : PointCall) (s : Cpu) (live : s.ms = none) :
    (run (pointArgs call) s).ms = none := by
  let a := step (prepareAddress call.destination .rdi) s
  let b := step (prepareAddress call.left .rsi) a
  have one := (congrArg Cpu.ms (address_effect s call.destination 0 live)).trans live
  have two := (congrArg Cpu.ms (address_effect a call.left 1 one)).trans one
  exact (congrArg Cpu.ms (rightEffect call b two)).trans two

structure PointFieldBranch (op : PointOperation) (i : Fin (pointCallList op).length)
    (base : Val) (auth : Authority) (s : Cpu) : Prop where
  args : PointAccess op base auth s (pointArgs (callAt op i))
  branch : SeedCallPlacement (pointImage op) base auth (fieldCallSiteCpu op i s) (callSite op i) (callDelta op i)
  pc : (fieldCalled op i s).rip = base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation)
  live : (fieldCalled op i s).ms = none
  returnWord : (fieldCalled op i s).mem.readSize .q ((fieldCalled op i s).regs.get .rsp) =
    base + BitVec.ofNat 64 (callSite op i + 5)
  returnCanonical : canonical (base + BitVec.ofNat 64 (callSite op i + 5)) = true
  operands : PointCallInputView (callAt op i) s (fieldCalled op i s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pointFieldBranch_fromMemory {op base auth s} (i : Fin (pointCallList op).length)
    (text : loaded (pointImage op) base s)
    (origin : s.rip = base + BitVec.ofNat 64 (pointCallArgsOffset op i))
    (code : CodeAuthority (pointImage op) base auth) (running : s.ms = none)
    (stack : FieldWriteBytes auth (s.regs.get .rsp - 8#64) 8)
    (leaf : canonical (base + BitVec.ofNat 64 (fieldTarget op (callAt op i).operation)) = true) :
    PointFieldBranch op i base auth s := by
  let t := fieldCallSiteCpu op i s
  let u := fieldCalled op i s
  let a := callAt op i
  have check := pointArgCheck op i
  have alive : t.ms = none := pointArgs_live a s running
  have place : PointAccess op base auth s (pointArgs a) :=
    fragmentPlacement_fromText check.1 origin text code (pointArgs_noData auth a s) alive
  have known := fragment_keepsText place code text
  have cursor : t.rip = base + BitVec.ofNat 64 (callSite op i) := by
    rw [show t.rip = _ from pointArgs_pc a s running, origin]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [← check.2.1]
    simp only [← show callAt op i = a from rfl]
    unfold pointArgs rightMove
    cases (callAt op i).right <;> simp [Nat.add_assoc]
  have callerSP : t.regs.get .rsp = s.regs.get .rsp := (pointArgs_effect a s running).stack
  have jump : t.rip + 5#64 + callDelta op i = base + BitVec.ofNat 64 (fieldTarget op a.operation) := by
    rw [cursor, BitVec.add_assoc base (BitVec.ofNat 64 (callSite op i)) 5#64,
      ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add, BitVec.add_assoc, callDelta]
    rw [BitVec.add_comm (BitVec.ofNat 64 (callSite op i + 5)), BitVec.sub_add_cancel]
  have assembly : SeedCallPlacement (pointImage op) base auth t (callSite op i) (callDelta op i) := by
    refine ⟨cursor, known, alive, ⟨?_, ?_⟩, jump.symm ▸ leaf⟩
    · rintro p ⟨j, bound, pos⟩
      change j < 5 at bound
      subst p
      rw [cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact code.code _ (by have h := check.2.2; omega)
    · intro e seen p valid
      unfold Crypto.SHA512Block.X86_64.seedCallAccess at seen
      rw [List.mem_singleton] at seen
      subst e
      obtain ⟨j, fit, eq⟩ := valid
      change j < 8 at fit
      subst p
      rw [callerSP]
      exact stack j fit
  have checked := pointCall_exact op i
  have linked := machineSeedCall_replays _ _ base auth t (callSite op i) (callDelta op i) checked.1 checked.2 assembly
  have state := Crypto.HMACSHA256.X86_64.direct_call t (callDelta op i) alive assembly.canonical
  have pos : u.rip = base + BitVec.ofNat 64 (fieldTarget op a.operation) := by rw [show u = _ from state]; exact jump
  have live : u.ms = none := by rw [show u = _ from state]; exact alive
  have returned : u.mem.readSize .q (u.regs.get .rsp) = base + BitVec.ofNat 64 (callSite op i + 5) := by
    rw [show u.mem.readSize .q (u.regs.get .rsp) = _ from linked.returnWord, cursor, BitVec.add_assoc,
      ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact ⟨place, assembly, pos, live, returned, (code.code _ check.2.2).1, pointCalled_fromBranch running assembly⟩

end Crypto.Ed25519.PublicKey.X86_64
