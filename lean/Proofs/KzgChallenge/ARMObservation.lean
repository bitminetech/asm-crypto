import Proofs.KzgChallenge.ARMCapacityTrace
import Proofs.KzgChallenge.ARMReturn
import Proofs.KzgFrFromDigest.ARMTrace
import Proofs.HMACSHA256.ARM64StraightTrace
import Proofs.HMACSHA256.ARM64FrameTrace
import Proofs.ARM64.ImportedConfidentialCall

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace Crypto.Kzg.Challenge.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodeRange runRange decodedEvents rangeEvents
  rangeDependenciesWithin range_agree_on decodedEvents_append
  save_code_events frameEnterEvents saveCode ShaCallResult)

def publicHeader (image : Image) : _root_.Crypto.HMACSHA256.Routine := ⟨0, image.linked.code.data⟩

theorem header_decoded (image : Image) :
    decodeRange (publicHeader image) 48 19 = some header := by
  cases image <;> decide +kernel

theorem header_public (image : Image) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (work : s.readReg64 .x2 = t.readReg64 .x2)
    (left : (runDecoded header s).status = .Running)
    (right : (runDecoded header t).status = .Running) :
    decodedEvents header s = decodedEvents header t := by
  have check : rangeDependenciesWithin (publicHeader image) 48 19 [.x2] [] = true := by
    cases image <;> decide +kernel
  have side (v : State) : runRange (publicHeader image) 48 19 v = some (runDecoded header v) := by
    simp [runRange, header_decoded image]
  have agrees : RegistersAgree [.x2] s t := by
    intro x hx
    have hr : x = .x2 := by simpa using hx
    simpa only [hr] using work
  have got := (range_agree_on check (side s) (side t) left right pc sp agrees).1
  simpa only [rangeEvents, header_decoded image, Option.map_some, Option.getD_some] using got

theorem commitment_tail_decoded (image : Image) :
    decodeRange (publicHeader image) 140 9 = some Fragment.blobTail.instructions := by
  cases image <;> decide +kernel

theorem commitment_tail_public (image : Image) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (dest : s.readReg64 .x10 = t.readReg64 .x10)
    (source : s.readReg64 .x21 = t.readReg64 .x21)
    (left : (runDecoded Fragment.blobTail.instructions s).status = .Running)
    (right : (runDecoded Fragment.blobTail.instructions t).status = .Running) :
    decodedEvents Fragment.blobTail.instructions s = decodedEvents Fragment.blobTail.instructions t := by
  have check : rangeDependenciesWithin (publicHeader image) 140 9 [.x10, .x21] [] = true := by
    cases image <;> decide +kernel
  have side (v : State) : runRange (publicHeader image) 140 9 v =
      some (runDecoded Fragment.blobTail.instructions v) := by
    simp [runRange, commitment_tail_decoded image]
  have agrees : RegistersAgree [.x10, .x21] s t := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact dest
    · exact source
  have got := (range_agree_on check (side s) (side t) left right pc sp agrees).1
  simpa only [rangeEvents, commitment_tail_decoded image, Option.map_some, Option.getD_some] using got

theorem digest_args_public (image : Image) (s t : State)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : (runDecoded Fragment.digestArgs.instructions s).status = .Running)
    (right : (runDecoded Fragment.digestArgs.instructions t).status = .Running) :
    decodedEvents Fragment.digestArgs.instructions s = decodedEvents Fragment.digestArgs.instructions t := by
  have decode : decodeRange (publicHeader image) 180 3 = some Fragment.digestArgs.instructions := by
    cases image <;> decide +kernel
  have check : rangeDependenciesWithin (publicHeader image) 180 3 [] [] = true := by
    cases image <;> decide +kernel
  have side (v : State) : runRange (publicHeader image) 180 3 v =
      some (runDecoded Fragment.digestArgs.instructions v) := by
    simp [runRange, decode]
  have agrees : RegistersAgree [] s t := by simp [RegistersAgree]
  have got := (range_agree_on check (side s) (side t) left right pc sp agrees).1
  simpa only [rangeEvents, decode, Option.map_some, Option.getD_some] using got

theorem branch_public (op : BitVec 64) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation (.bl op) s = instructionObservation (.bl op) t :=
  Crypto.AES128CTR.ARM64.call_observation_public _ pc sp

structure SamePublic {image : Image} {base : Word} (a b : Invocation image base) : Prop where
  stack : a.cpu.sp = b.cpu.sp
  link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  output : a.cpu.readReg64 .x3 = b.cpu.readReg64 .x3
  blob : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
  commitment : a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
  scratch : a.cpu.readReg64 .x2 = b.cpu.readReg64 .x2

theorem SamePublic.work {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) : scratchData a.cpu = scratchData b.cpu :=
  congrArg (· + 8#64) same.scratch

theorem hash_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {outA outB hashedA hashedB : State}
    {setupA setupB traceA traceB : List InstructionObservation}
    (left : HashPath a outA hashedA setupA traceA) (right : HashPath b outB hashedB setupB traceB) :
    traceA = traceB := by
  let s := hashEntry image base outA
  let t := hashEntry image base outB
  have l := hash_entry_regs a outA left.copy
  have r := hash_entry_regs b outB right.copy
  have first := left.hash
  have second := right.hash
  clear left right
  cases first with
  | scalar slow _ first =>
    cases second with
    | sha fast => simp [slow] at fast
    | scalar _ _ second =>
      obtain ⟨lExtent, lEntry⟩ := first.caller
      obtain ⟨rExtent, rEntry⟩ := second.caller
      have agrees : SamePublicCall s t := by
        refine ⟨l.1.trans (same.work.trans r.1.symm),
          l.2.1.trans ((congrArg (· + 131200#64) same.work).trans r.2.1.symm),
          l.2.2.2.2.1.trans ((congrArg (· - 96#64) same.stack).trans r.2.2.2.2.1.symm),
          l.2.2.2.2.2.1.trans r.2.2.2.2.2.1.symm, ?_⟩
        exact lEntry.offsetValue.trans rEntry.offsetValue.symm
      have length : (message a.blob a.commitment).bytes.size = (message b.blob b.commitment).bytes.size := by
        rw [message_size, message_size]
      exact (sha256_observations_equal (address image base .hash) s t _ _
        (caller_entry_inputs _ _ _ lExtent lEntry) (caller_entry_inputs _ _ _ rExtent rEntry)
        agrees length _ _ _ _ first.trace second.trace).1
  | sha fast _ _ projectA argsA ranA =>
    cases second with
    | scalar slow => simp [fast] at slow
    | sha _ _ _ projectB argsB ranB =>
      have link := l.2.2.2.2.2.1.trans r.2.2.2.2.2.1.symm
      rw [projectA, projectB] at link
      have eq := Accelerated.same_trace ranA.hash ranB.hash
        (argsA.stack.trans ((congrArg (· - 96#64) same.stack).trans argsB.stack.symm))
        (argsA.input.trans (same.work.trans argsB.input.symm))
        (argsA.output.trans ((congrArg (· + 131200#64) same.work).trans argsB.output.symm)) link
      exact congrArg (List.map Crypto.ARM64.SHA.Event.observation) eq

theorem before_blob_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) :
    beforeBlob a.cpu = beforeBlob b.cpu := by
  have pc := a.pc.trans b.pc.symm
  have framePC : (framed a.cpu).pc = (framed b.cpu).pc := by
    change a.cpu.pc + 28#64 = b.cpu.pc + 28#64
    rw [pc]
  have frameSP : (framed a.cpu).sp = (framed b.cpu).sp := by
    rw [framed_stack, framed_stack, same.stack]
  have read (c : Invocation image base) :
      (framed c.cpu).mem.canRead ((framed c.cpu).readReg64 .x2) 8 = true := by
    have h := c.read_shared (r := capacityRegion c.cpu) (by simp [sharedRegions]) 0 8 (by change 8 ≤ 8; decide)
    change (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).canRead (c.cpu.readReg64 .x2) 8 = true
    unfold Crypto.HMACSHA256.ARM64.frameMem
    rw [Crypto.HMACSHA256.ARM64.writeWords_canRead]
    simpa [capacityRegion] using h
  have okPC : (accepted a.cpu).pc = (accepted b.cpu).pc :=
    congrArg (· + 20#64) framePC
  have guardTrace : decodedEvents Qualified.checkOps (framed a.cpu) =
      decodedEvents Qualified.checkOps (framed b.cpu) := by
    have address : (framed a.cpu).readReg64 .x2 = (framed b.cpu).readReg64 .x2 := same.scratch
    rw [Qualified.capacity_events _ (read a), Qualified.capacity_events _ (read b),
      guard_effect a, guard_effect b, address, framePC, frameSP, okPC]
  have headerLive (c : Invocation image base) :
      (runDecoded header (accepted c.cpu)).status = .Running := by
    rw [entry_effect c]
    exact c.running
  have headerTrace := header_public image (accepted a.cpu) (accepted b.cpu)
    okPC frameSP same.scratch (headerLive a) (headerLive b)
  have stack : (blobStart a.cpu).sp = (blobStart b.cpu).sp := frameSP
  have start : startEvents a.cpu = startEvents b.cpu := by
    simp only [startEvents, Fragment.instructions, frame_observes a, frame_observes b,
      guardTrace, headerTrace, pc, same.stack]
  unfold beforeBlob
  rw [start, blob_start_pc, blob_start_pc, pc,
    stack, (blob_start_regs a.cpu).1, (blob_start_regs b.cpu).1, same.blob,
    (blob_start_regs a.cpu).2.1, (blob_start_regs b.cpu).2.1, same.work]

theorem before_hash_public {image : Image} {base : Word} {a b : Invocation image base}
    {u v : State} (same : SamePublic a b)
    (l : BlobCopyPrefix (blobStart a.cpu) u 8192 8192)
    (r : BlobCopyPrefix (blobStart b.cpu) v 8192 8192) :
    beforeHash image u = beforeHash image v := by
  have pc : u.pc = v.pc := by rw [l.pc, r.pc, blob_start_pc, blob_start_pc, a.pc, b.pc]
  have sp : u.sp = v.sp := by
    rw [l.stack, r.stack]
    change a.cpu.sp - 96#64 = b.cpu.sp - 96#64
    rw [same.stack]
  have dst : u.readReg64 .x10 = v.readReg64 .x10 := by
    rw [l.dest, r.dest, (blob_start_regs a.cpu).2.1, (blob_start_regs b.cpu).2.1, same.work]
  have src : u.readReg64 .x21 = v.readReg64 .x21 := by
    rw [l.other .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
      r.other .x21 (by decide) (by decide) (by decide) (by decide) (by decide),
      (blob_start_regs a.cpu).2.2.2.2.2.1, (blob_start_regs b.cpu).2.2.2.2.2.1, same.commitment]
  have one := commitment_post a u l
  have two := commitment_post b v r
  have live (c : Invocation image base) (x : State)
      (copy : BlobCopyPrefix (blobStart c.cpu) x 8192 8192) :
      (runDecoded Fragment.blobTail.instructions x).status = .Running := by
    change (runDecoded (copyCommitment ++ callArguments .x22) x).status = _
    rw [Crypto.Poly1305.ARM64.run_append]
    change (runDecoded (callArguments .x22) (committed x)).status = _
    rw [argument_effect _ _ (.inl rfl)]
    exact (commitment_post c x copy).2.2.2.1.trans (copy.live.trans c.running)
  have pcArg : (argumentState (committed u) .x22).pc = (argumentState (committed v) .x22).pc := by
    change (committed u).pc + 12#64 = (committed v).pc + 12#64
    rw [one.1, two.1, pc]
  have spArg : (argumentState (committed u) .x22).sp = (argumentState (committed v) .x22).sp :=
    one.2.2.1.trans (sp.trans two.2.2.1.symm)
  unfold beforeHash
  rw [commitment_tail_public image u v pc sp dst src (live a u l) (live b v r)]
  exact congrArg (fun e => decodedEvents Fragment.blobTail.instructions v ++ [e])
    (Crypto.AES128CTR.ARM64.call_observation_public _ pcArg spArg)

theorem prepare_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {outA outB hashedA hashedB : State}
    {setupA setupB traceA traceB : List InstructionObservation}
    (left : HashPath a outA hashedA setupA traceA) (right : HashPath b outB hashedB setupB traceB) :
    setupA = setupB := by
  rw [left.prepareTrace, right.prepareTrace, before_blob_public same, before_hash_public same left.copy right.copy]

private theorem digest_child_public {base : Word} {a b outA outB : State}
    {hA : Digest.Passing base a} {hB : Digest.Passing base b}
    {traceA traceB : List InstructionObservation}
    (left : Digest.Execution hA traceA outA) (right : Digest.Execution hB traceB outB)
    (sp : a.sp = b.sp) (input : a.readReg64 .x0 = b.readReg64 .x0)
    (output : a.readReg64 .x1 = b.readReg64 .x1) (link : a.readReg64 .lr = b.readReg64 .lr) :
    traceA = traceB := by
  obtain ⟨a₀, a₁, a₂, pathA, eqA⟩ := left.trace
  obtain ⟨b₀, b₁, b₂, pathB, eqB⟩ := right.trace
  rw [eqA, eqB]
  apply Crypto.Kzg.FrFromDigest.ARM64.public_trace _ pathA pathB
  exact ⟨sp, input, output, link⟩

theorem digest_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {u v hashU hashV resultU resultV : State}
    {setupU setupV shaU shaV argsU argsV frU frV : List InstructionObservation}
    {left : HashPath a u hashU setupU shaU} {right : HashPath b v hashV setupV shaV}
    (one : BeforeReturn left resultU argsU frU) (two : BeforeReturn right resultV argsV frV) :
    argsU = argsV ∧ frU = frV := by
  have l := fr_entry_regs left
  have r := fr_entry_regs right
  have pc := (digest_base left).trans (digest_base right).symm
  have stack := l.2.2.1.trans ((congrArg (· - 96#64) same.stack).trans r.2.2.1.symm)
  have st : hashU.sp = hashV.sp := stack
  have out := l.1.trans (same.output.trans r.1.symm)
  have src := l.2.1.trans ((congrArg (· + 131200#64) same.work).trans r.2.1.symm)
  have live (s : State) (h : s.status = .Running) :
      (runDecoded Fragment.digestArgs.instructions s).status = .Running := by
    change (runDecoded (callArguments .x19) s).status = _
    rw [argument_effect _ _ (.inr rfl)]
    exact h
  constructor
  · rw [one.wrapperTrace, two.wrapperTrace]
    unfold beforeDigest
    rw [digest_args_public image hashU hashV pc st (live hashU left.result.running) (live hashV right.result.running)]
    exact congrArg (fun e => decodedEvents Fragment.digestArgs.instructions hashV ++ [e])
      (Crypto.AES128CTR.ARM64.call_observation_public _ (congrArg (· + 12#64) pc) st)
  · have link : (frEntry image base hashU).readReg64 .lr = (frEntry image base hashV).readReg64 .lr := by
      change (base + 196#64 : Word) = base + 196#64
      rfl
    exact digest_child_public one.digestRun two.digestRun stack src out link


theorem return_public {image : Image} {base : Word} {a b : Invocation image base}
    (same : SamePublic a b) {u v hashU hashV resultU resultV : State}
    {setupU setupV shaU shaV argsU argsV frU frV : List InstructionObservation}
    {left : HashPath a u hashU setupU shaU} {right : HashPath b v hashV setupV shaV}
    (one : BeforeReturn left resultU argsU frU) (two : BeforeReturn right resultV argsV frV) :
    returnEvents resultU = returnEvents resultV := by
  have l := start_restoration (restoration_ready one)
  have r := start_restoration (restoration_ready two)
  have sp : resultU.sp = resultV.sp :=
    l.stack.trans ((congrArg (· - 96#64) same.stack).trans r.stack.symm)
  have jump : decodedEvents Fragment.leaveSuccess.instructions resultU =
      decodedEvents Fragment.leaveSuccess.instructions resultV := by
    change [⟨resultU.pc, resultU.pc + 8#64, resultU.sp, resultU.sp, []⟩] =
      ([⟨resultV.pc, resultV.pc + 8#64, resultV.sp, resultV.sp, []⟩] : List InstructionObservation)
    rw [one.returned, two.returned, sp]
  unfold returnEvents
  rw [jump]
  apply congrArg (List.append _)
  change decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (returnStart resultU) =
    decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (returnStart resultV)
  rw [Crypto.HMACSHA256.ARM64.restore_code_events _ _ l.aligned l.readable,
    Crypto.HMACSHA256.ARM64.restore_code_events _ _ r.aligned r.readable]
  have linkU := l.preserved ⟨1, by decide⟩
  have linkV := r.preserved ⟨1, by decide⟩
  change (returnStart resultU).mem.read64 ((returnStart resultU).sp + 8#64) = a.cpu.readReg64 .lr at linkU
  change (returnStart resultV).mem.read64 ((returnStart resultV).sp + 8#64) = b.cpu.readReg64 .lr at linkV
  rw [returnStart_pc, returnStart_pc, one.returned, two.returned, linkU, linkV, l.stack, r.stack, same.stack, same.link]

end Crypto.Kzg.Challenge.ARM64
