import Proofs.SHA512Blocks.X86OrdinaryInitReplay

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64 (seedDecode seedCall seedCallAccess updateArgs MachineSeedCallView MachineSeedPath
  SeedCallPlacement machineSeedCall_replays)
open Crypto.SHA512CallerRebindImage.X86_64 (entry update)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

theorem updateArgs_effect (s : Cpu) (live : s.ms = none) :
    let t := run updateArgs s
    t.rip = s.rip + 6#64 ∧ t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp ∧
      t.regs.get .rdi = s.regs.get .rsp ∧ t.regs.get .rsi = s.regs.get .rbx := by
  simp (config := {decide := true}) [updateArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

structure OrdinaryUpdateEntry (base : Val) (rights : Authority) (s : Cpu) : Prop where
  args : WrapperAccess base rights (initialized s) updateArgs
  call : SeedCallPlacement entry base rights (updateSite s) 37 134#64
  target : MachineSeedCallView seedDecode entry base rights (updateSite s) (updateEntry s) 134#64
  pc : (updateEntry s).rip = base + 176#64
  stack : (updateEntry s).regs.get .rsp = s.regs.get .rsp - 272#64
  context : (updateEntry s).regs.get .rdi = s.regs.get .rsp - 264#64
  descriptor : (updateEntry s).regs.get .rsi = s.regs.get .rdi
  text : loaded update (base + 176#64) (updateEntry s)

set_option maxRecDepth 8192 in
theorem ordinaryUpdateEntry {base : Val} {s : Cpu} {message : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s message extent auth) :
    OrdinaryUpdateEntry base (logicalAuthority base s message extent) s := by
  let rights := logicalAuthority base s message extent
  let memory := callMemory base s extent
  let site := updateSite s
  have start := callerInitMemory caller
  have placed := callerInitPlacement caller
  have state := callerInitialized caller
  have bodyCode := codeAuthority caller update 176 (by decide +kernel)
  have kept {text : List (Array UInt8)} {addr : Val} (authority : CodeAuthority text addr rights)
      (code : loaded text addr s) : loaded text addr (initialized s) := by
    have afterSetup := fragment_keepsOtherText placed.setup authority code
    have afterCall := directKeepsText (decoder := seedDecode) placed.call authority afterSetup
    intro j inside
    let p := addr + BitVec.ofNat 64 j
    let buf := regionSlice memory.frame 768 72
    have fit : 768 + 72 ≤ memory.frame.bytes := by change 768 + 72 ≤ 1032; decide
    have loc : s.regs.get .rsp - 264#64 = buf.base := by
      change s.regs.get .rsp - 264#64 = s.regs.get .rsp - 1032#64 + 768#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    have apart : 72 ≤ (p - (s.regs.get .rsp - 264#64)).toNat := by
      rw [loc]
      exact caller_outside_delta buf (regionSlice_valid _ 768 72 caller.memory.frameValid fit) p (fun h =>
        authority.separate p (authority.code j inside).2 (.inr (regionSlice_inside _ 768 72 caller.memory.frameValid fit p h)))
    have mem := read8_of_cell p ((congrArg (fun m : Arm64.Memory => m.cells p) state.memory).trans
      (writeWords_outside _ _ _ 9 p apart))
    exact (congrArg UInt8.ofBitVec ((byteView_read _ _).symm.trans (mem.trans (byteView_read _ _)))).trans
      (afterCall j inside)
  have shape := updateArgs_effect (initialized s) state.live
  have loadedWrapper := kept start.wrapperCode start.wrapperBytes
  have noData : Crypto.Ed25519.PublicKey.X86_64.observedDataGrants rights updateArgs (initialized s) := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have args : WrapperAccess base rights (initialized s) updateArgs :=
    fragmentPlacement_fromText (show checkedFragment seedDecode entry 31 updateArgs = true by decide +kernel)
      state.pc loadedWrapper start.wrapperCode noData shape.2.1
  have atSite : site.rip = base + 37#64 := shape.1.trans (by rw [state.pc, BitVec.add_assoc]; rfl)
  have stack : site.regs.get .rsp = s.regs.get .rsp - 264#64 := shape.2.2.1.trans state.stack
  have link : site.regs.get .rsp - 8#64 = s.regs.get .rsp - 272#64 := by rw [stack, BitVec.sub_sub]; rfl
  have target : site.rip + 5#64 + 134#64 = base + 176#64 := by rw [atSite]; simp only [BitVec.add_assoc]; rfl
  have branch : SeedCallPlacement entry base rights site 37 134#64 := by
    refine ⟨atSite, fragment_keepsOtherText args start.wrapperCode loadedWrapper, shape.2.1, ⟨?_, ?_⟩, ?_⟩
    · rintro p ⟨j, hj, eq⟩
      change j < 5 at hj
      subst p
      rw [atSite, BitVec.add_assoc, ← BitVec.ofNat_add]
      have bytes : 42 ≤ Crypto.Keccak256.byteLength entry := by decide +kernel
      exact start.wrapperCode.code (37 + j) (by omega)
    · intro a ha p hp
      unfold seedCallAccess at ha
      rw [List.mem_singleton] at ha
      subst a
      obtain ⟨j, hj, eq⟩ := hp
      change j < 8 at hj
      subst p
      change canonical (site.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ rights.writable _
      rw [link]
      exact start.stack j (by omega)
    · rw [target]
      simpa using (bodyCode.code 0 (by decide +kernel)).1
  have ran := machineSeedCall_replays seedDecode entry base rights site 37 134#64 (by decide) wrapperDispatches.2.1 branch
  have effect := call_operands site 134#64 shape.2.1 branch.canonical
  have saved := state.saved .rbx (by decide) (by decide)
  have initSite := initSite_view start
  have initRBX := (call_operands (Caller.initSite s) 49#64 initSite.live placed.call.canonical).2.2.2.1
  have descriptor := shape.2.2.2.2.trans (saved.trans (initRBX.trans initSite.descriptor))
  exact ⟨args, branch, ran, ran.pc.trans target, ran.stack.trans link,
    effect.1.trans (shape.2.2.2.1.trans state.stack), effect.2.1.trans descriptor,
    directKeepsText (decoder := seedDecode) branch bodyCode
      (fragment_keepsOtherText args bodyCode (kept bodyCode caller.image.stream))⟩

end Crypto.SHA512Blocks.X86_64.Caller
