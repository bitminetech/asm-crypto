import Proofs.Ed25519Hash.RISCV64OuterFrame

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode forwardEven)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Final (Input)
open Crypto.Reference.SHA512Update (updateByteList)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.SHA512Update.RISCV64
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Ed25519.Hash (initial input_eq_of_components prefix_update_count prefixDescriptor_layout)

def shaRegion (base : Addr) : Region := ⟨shaBase base, 3032⟩
def wrapperRegion (base : Addr) : Region := ⟨base, byteLength unixImage + 2⟩
def messageRegion (s : CPU) (extent : Nat) : Region := ⟨s.reg 12#5, extent⟩
def lengthRegion (s : CPU) : Region := ⟨s.reg 11#5, 8⟩
def digestRegion (s : CPU) : Region := ⟨s.reg 13#5, 64⟩

structure StreamingCall (base : Addr) where
  cpu : CPU
  words : Nat
  prefixBytes : ByteArray
  message : ByteList
  extent : Nat
  pc : cpu.pc = base
  text : WrapperText base cpu
  opening : OpeningMemory cpu words
  initLink : InitLink base cpu
  updateLink : UpdateLink base cpu
  shaRAM : RAMWindow (shaBase base) 3032
  prefixWidth : prefixBytes.size = 8 * words
  prefixValue : ∀ i : Fin prefixBytes.size,
    cpu.mem.read8 (cpu.reg 10#5 + BitVec.ofNat 64 i.val) = prefixBytes[i.val]!.toBitVec
  prefixFixed : ∀ i : Fin prefixBytes.size, ((cpu.mem.perm (cpu.reg 10#5 + BitVec.ofNat 64 i.val)).w &&
    !(cpu.mem.perm (cpu.reg 10#5 + BitVec.ofNat 64 i.val)).x) = false
  messageRAM : RAMWindow (cpu.reg 12#5) extent
  messageAligned : (cpu.reg 12#5).toNat % 8 = 0
  messageLayout : message.WellFormed
  messageFits : message.size ≤ extent
  messageValue : EncodedByteList cpu.mem (cpu.reg 12#5) message
  messageRead : ∀ p, (messageRegion cpu extent).Contains p → cpu.mem.canRead p 1 = true
  messageFixed : ∀ p, (messageRegion cpu extent).Contains p →
    ((cpu.mem.perm p).w && !(cpu.mem.perm p).x) = false
  messageFrame : (fullFrame cpu).Disjoint (messageRegion cpu extent)
  totalFits : prefixBytes.size + message.bytes.size < 2^64

def StreamingCall.scope {base : Addr} (c : StreamingCall base) : BorrowScope where
  shared p := (prefixRegion c.cpu c.words).Contains p ∨ (lengthRegion c.cpu).Contains p ∨
    (messageRegion c.cpu c.extent).Contains p ∨ (wrapperRegion base).Contains p ∨ (shaRegion base).Contains p
  exclusive p := (fullFrame c.cpu).Contains p ∨ (digestRegion c.cpu).Contains p

theorem StreamingCall.prefixLength {base : Addr} (c : StreamingCall base) :
    c.prefixBytes.size = 32 ∨ c.prefixBytes.size = 64 := by
  rcases c.opening.length with h | h
  · exact .inl (by rw [c.prefixWidth, h])
  · exact .inr (by rw [c.prefixWidth, h])

theorem StreamingCall.initFits {base : Addr} (c : StreamingCall base) :
    initial.count.toNat + c.prefixBytes.size < 2^64 := by
  change 0 + c.prefixBytes.size < 2^64
  have := c.totalFits
  omega

def StreamingCall.prefixed {base : Addr} (c : StreamingCall base) : Input :=
  (updateByteList initial (prefixDescriptor c.prefixBytes) c.initFits).2

theorem StreamingCall.prefixedCount {base : Addr} (c : StreamingCall base) :
    c.prefixed.count.toNat = c.prefixBytes.size :=
  prefix_update_count c.prefixBytes.data c.initFits

theorem StreamingCall.payloadFits {base : Addr} (c : StreamingCall base) :
    c.prefixed.count.toNat + c.message.bytes.size < 2^64 := by
  rw [c.prefixedCount]
  exact c.totalFits

def StreamingCall.fullInput {base : Addr} (c : StreamingCall base) : Input :=
  (updateByteList c.prefixed c.message c.payloadFits).2

theorem StreamingCall.readMessage {base : Addr} (c : StreamingCall base) {out : CPU} {events}
    (path : BorrowedSailTrace c.scope.protected c.cpu events out) :
    EncodedByteList out.mem (c.cpu.reg 12#5) c.message := by
  apply c.messageValue.preserved c.messageLayout c.messageFits c.messageRAM.noWrap
  exact fun p h => path.keepsUnwritable p (c.messageFixed p h)

theorem StreamingCall.messageDescriptor {base : Addr} (c : StreamingCall base) :
    UpdateDescriptor c.cpu (c.cpu.reg 12#5) c.extent := by
  have valid : (fullFrame c.cpu).Valid := c.updateLink.frameRAM.noWrap
  refine ⟨c.messageRAM, c.messageAligned, ?_, ?_, c.messageRead⟩
  · exact disjoint_subsets c.messageFrame
      (regionSlice_inside _ 864 200 valid (by change 864 + 200 ≤ 1280; decide)) (fun _ h => h)
  · exact disjoint_subsets c.messageFrame
      (regionSlice_inside _ 0 864 valid (by change 0 + 864 ≤ 1280; decide)) (fun _ h => h)

theorem update_congr {a b : Input} (same : a = b) (message : ByteList)
    (fa : a.count.toNat + message.bytes.size < 2^64)
    (fb : b.count.toNat + message.bytes.size < 2^64) :
    (updateByteList a message fa).2 = (updateByteList b message fb).2 := by cases same; rfl

private theorem updateSubset {base : Addr} (c : StreamingCall base) {s : CPU} {extent : Nat}
    (sp : s.reg 2#5 = frameBase c.cpu) (ctx : s.reg 10#5 = frameBase c.cpu)
    (descriptor : ∀ p, (descriptorRegion s extent).Contains p → c.scope.protected p)
    (p : Addr) (used : (updateScope (updateBase base) s extent).protected p) :
    c.scope.protected p := by
  have frame := c.updateLink.frameRAM.noWrap
  have sha := c.shaRAM.noWrap
  rcases used with (d | code) | (context | stack)
  · exact descriptor p d
  · refine .inl (.inr (.inr (.inr (.inr ?_))))
    exact regionSlice_inside (shaRegion base) 176 2792 sha (by change 176 + 2792 ≤ 3032; decide) p code
  · rw [contextMem ctx] at context
    exact .inr (.inl (regionSlice_inside _ 864 200 frame (by change 864 + 200 ≤ 1280; decide) p context))
  · rw [stackMem sp] at stack
    exact .inr (.inl (regionSlice_inside _ 0 864 frame (by change 0 + 864 ≤ 1280; decide) p stack))

def prefixEntry {base : Addr} (c : StreamingCall base) : CPU :=
  execute (HashChild.phase .prefix).program (initialized c.cpu c.words)

def prefixEvents {base : Addr} (c : StreamingCall base) :=
  initializedEvents c.cpu c.words ++ observePolyCode (HashChild.phase .prefix).program
    (initialized c.cpu c.words)

structure PrefixReady {base : Addr} (c : StreamingCall base) where
  path : BorrowedSailTrace c.scope.protected c.cpu (prefixEvents c) (prefixEntry c)
  resources : UpdateResources base (prefixEntry c) (prefixDescriptor c.prefixBytes) 88
  sp : (prefixEntry c).reg 2#5 = frameBase c.cpu
  context : (prefixEntry c).reg 10#5 = frameBase c.cpu
  descriptor : (prefixEntry c).reg 11#5 = descriptorAddress c.cpu
  link : (prefixEntry c).reg 1#5 = base + 78#64
  output : (prefixEntry c).reg 8#5 = c.cpu.reg 13#5
  message : (prefixEntry c).reg 9#5 = c.cpu.reg 12#5
  saved : OuterSaved c.cpu (prefixEntry c)
  initial : readInput (prefixEntry c).mem ((prefixEntry c).reg 10#5) = Crypto.Ed25519.Hash.initial

theorem PrefixReady.fits {base : Addr} {c : StreamingCall base} (r : PrefixReady c) :
    (readInput (prefixEntry c).mem ((prefixEntry c).reg 10#5)).count.toNat + c.prefixBytes.size < 2^64 := by
  rw [r.initial]
  exact c.initFits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
attribute [local irreducible] Crypto.SHA512.RISCV64.rvRun in
theorem prefixReady {base : Addr} (c : StreamingCall base)
    (rights : ScopedPermissions c.scope c.cpu.mem) : Nonempty (PrefixReady c) := by
  obtain ⟨before, init⟩ := initialized_replay c.text c.pc rights c.opening c.initLink
  obtain ⟨edge, toUpdate⟩ := linkedHandoff (base := base) .prefix (c.text.keep before) init.pc (rights.preserved before.permissions)
  have path := before.append toUpdate
  have pc : (prefixEntry c).pc = updateBase base := edge.pc.trans (by rw [updateBase, shaBase, BitVec.add_assoc]; rfl)
  have ctx : (prefixEntry c).reg 10#5 = frameBase c.cpu := edge.context.trans init.sp
  have sp : (prefixEntry c).reg 2#5 = frameBase c.cpu :=
    (edge.saved 2#5 (by decide) (by decide) (by decide)).trans init.sp
  have desc : (prefixEntry c).reg 11#5 = descriptorAddress c.cpu :=
    edge.argument.trans (congrArg (· + 208#64) init.sp)
  obtain ⟨header, view⟩ := opened_replay c.text c.pc rights c.opening
  have encoded := init.descriptor c.opening c.prefixBytes c.prefixWidth
    (copied_descriptor view (view.placement c.opening) header c.prefixBytes c.prefixWidth c.prefixValue c.prefixFixed)
  have memory : (prefixEntry c).mem = (initialized c.cpu c.words).mem := edge.memory
  have returnEven : ((prefixEntry c).reg 1#5).toNat % 2 = 0 :=
    edge.link.symm ▸ forwardEven base 78 c.text.even (by decide)
  have resources := c.updateLink.resources path pc sp ctx desc c.updateLink.prefixDescriptor
    (prefixDescriptor_layout c.prefixBytes c.prefixLength) (Nat.le_refl _) (memory.symm ▸ encoded) returnEven
  refine ⟨⟨path, resources, sp, ctx, desc, edge.link, ?_, ?_, ?_, ?_⟩⟩
  · exact (edge.saved 8#5 (by decide) (by decide) (by decide)).trans init.output
  · exact (edge.saved 9#5 (by decide) (by decide) (by decide)).trans init.message
  · intro p hit
    rw [memory]
    exact initial_saved c.updateLink.frameRAM.noWrap init view (view.placement c.opening) p hit
  · rw [ctx, memory]
    exact init.context

theorem PrefixReady.subset {base : Addr} {c : StreamingCall base} (r : PrefixReady c) :
    ∀ p, (updateScope (updateBase base) (prefixEntry c) 88).protected p → c.scope.protected p :=
  updateSubset c r.sp r.context (fun p desc => by
    have eq : descriptorRegion (prefixEntry c) 88 = prefixDescFrame c.cpu := by
      rw [descriptorRegion, r.descriptor, descriptorAddress, prefixDescFrame, regionSlice, frameBase_eq,
        BitVec.add_assoc]
      rfl
    rw [eq] at desc
    exact .inr (.inl (regionSlice_inside _ 1072 88 c.updateLink.frameRAM.noWrap
      (by change 1072 + 88 ≤ 1280; decide) p desc)))

theorem update_keeps_outer {base : Addr} {c : StreamingCall base} {s out : CPU} {extent : Nat}
    (sp : s.reg 2#5 = frameBase c.cpu) (ctx : s.reg 10#5 = frameBase c.cpu)
    (frame : ∀ p, ¬(updateScope (updateBase base) s extent).exclusive p → out.mem.cells p = s.mem.cells p)
    (saved : OuterSaved c.cpu s) : OuterSaved c.cpu out := by
  have valid : (fullFrame c.cpu).Valid := c.updateLink.frameRAM.noWrap
  intro p hit
  refine (frame p ?_).trans (saved p hit)
  rintro (state | stack)
  · rw [contextMem ctx] at state
    exact Crypto.HMACSHA256.regionSlices_disjoint _ 864 200 1168 104 valid (by decide)
      (by change 1168 + 104 ≤ 1280; decide) p ⟨state, hit⟩
  · rw [stackMem sp] at stack
    exact Crypto.HMACSHA256.regionSlices_disjoint _ 0 864 1168 104 valid (by decide)
      (by change 1168 + 104 ≤ 1280; decide) p ⟨stack, hit⟩

def messageEntry (s : CPU) : CPU := execute (HashChild.phase .message).program s

structure MessageReady {base : Addr} (c : StreamingCall base) (s : CPU) (prefixTrace : List (List Access)) where
  events : List (List Access)
  path : BorrowedSailTrace c.scope.protected c.cpu events (messageEntry s)
  resources : UpdateResources base (messageEntry s) c.message c.extent
  sp : (messageEntry s).reg 2#5 = frameBase c.cpu
  context : (messageEntry s).reg 10#5 = frameBase c.cpu
  descriptor : (messageEntry s).reg 11#5 = c.cpu.reg 12#5
  link : (messageEntry s).reg 1#5 = base + 86#64
  output : (messageEntry s).reg 8#5 = c.cpu.reg 13#5
  saved : OuterSaved c.cpu (messageEntry s)
  prefixed : readInput (messageEntry s).mem ((messageEntry s).reg 10#5) = c.prefixed

  observed : events = (prefixEvents c ++ prefixTrace) ++
    observePolyCode (HashChild.phase .message).program s

theorem MessageReady.fits {base : Addr} {c : StreamingCall base} {s : CPU} {prefixTrace} (r : MessageReady c s prefixTrace) :
    (readInput (messageEntry s).mem ((messageEntry s).reg 10#5)).count.toNat + c.message.bytes.size < 2^64 := by
  rw [r.prefixed]
  exact c.payloadFits

theorem MessageReady.subset {base : Addr} {c : StreamingCall base} {s : CPU} {prefixTrace} (r : MessageReady c s prefixTrace) :
    ∀ p, (updateScope (updateBase base) (messageEntry s) c.extent).protected p → c.scope.protected p :=
  updateSubset c r.sp r.context (fun p desc => by
    have eq : descriptorRegion (messageEntry s) c.extent = messageRegion c.cpu c.extent := by
      rw [descriptorRegion, messageRegion, r.descriptor]
    rw [eq] at desc
    exact .inl (.inr (.inr (.inl desc))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
attribute [local irreducible] Crypto.SHA512.RISCV64.rvRun in
theorem messageReady {base : Addr} (c : StreamingCall base) (r : PrefixReady c)
    (rights : ScopedPermissions c.scope c.cpu.mem) {s : CPU} {events}
    (update : BorrowedSailTrace c.scope.protected (prefixEntry c) events s)
    (outcome : UpdateOutcome (prefixEntry c) s (prefixDescriptor c.prefixBytes) r.fits)
    (frame : ∀ p, ¬(updateScope (updateBase base) (prefixEntry c) 88).exclusive p →
      s.mem.cells p = (prefixEntry c).mem.cells p) :
    Nonempty (MessageReady c s events) := by
  have before := r.path.append update
  have returnPC : s.pc = base + 78#64 := outcome.abi.pc.trans r.link
  obtain ⟨edge, stepped⟩ := linkedHandoff (base := base) .message (c.text.keep before) returnPC
    (rights.preserved before.permissions)
  have path := before.append stepped
  have pc : (messageEntry s).pc = updateBase base := edge.pc.trans (by rw [updateBase, shaBase, BitVec.add_assoc]; rfl)
  have oldSP := outcome.abi.stack.trans r.sp
  have ctx : (messageEntry s).reg 10#5 = frameBase c.cpu := edge.context.trans oldSP
  have sp : (messageEntry s).reg 2#5 = frameBase c.cpu :=
    (edge.saved 2#5 (by decide) (by decide) (by decide)).trans oldSP
  have message : s.reg 9#5 = c.cpu.reg 12#5 := (outcome.abi.saved 2).trans r.message
  have desc : (messageEntry s).reg 11#5 = c.cpu.reg 12#5 := edge.argument.trans message
  have even : ((messageEntry s).reg 1#5).toNat % 2 = 0 :=
    edge.link.symm ▸ forwardEven base 86 c.text.even (by decide)
  have resources := c.updateLink.resources path pc sp ctx desc c.messageDescriptor c.messageLayout c.messageFits
    (c.readMessage path) even
  refine ⟨⟨_, path, resources, sp, ctx, desc, edge.link, ?_, ?_, ?_, rfl⟩⟩
  · exact (edge.saved 8#5 (by decide) (by decide) (by decide)).trans ((outcome.abi.saved 1).trans r.output)
  · intro p hit
    have memory : (messageEntry s).mem = s.mem := edge.memory
    rw [memory]
    exact update_keeps_outer r.sp r.context frame r.saved p hit
  · have value := input_eq_of_components _ _ outcome.state.chain outcome.state.count outcome.state.tail
    have whole := value.trans (update_congr r.initial (prefixDescriptor c.prefixBytes) r.fits c.initFits)
    change readInput (messageEntry s).mem _ = _
    have mem : (messageEntry s).mem = s.mem := edge.memory
    rw [mem, ctx, ← r.context]
    exact whole

structure Streamed {base : Addr} (c : StreamingCall base) (out : CPU) (events : List (List Access)) : Prop where
  path : BorrowedSailTrace c.scope.protected c.cpu events out
  pc : out.pc = base + 86#64
  sp : out.reg 2#5 = frameBase c.cpu
  output : out.reg 8#5 = c.cpu.reg 13#5
  saved : OuterSaved c.cpu out
  state : readInput out.mem (frameBase c.cpu) = c.fullInput

theorem finishStreaming {base : Addr} {c : StreamingCall base} {s out : CPU} {events prefixTrace}
    (m : MessageReady c s prefixTrace) (update : BorrowedSailTrace c.scope.protected (messageEntry s) events out)
    (value : UpdateOutcome (messageEntry s) out c.message m.fits)
    (frame : ∀ p, ¬(updateScope (updateBase base) (messageEntry s) c.extent).exclusive p →
      out.mem.cells p = (messageEntry s).mem.cells p) :
    Streamed c out (m.events ++ events) := by
  refine ⟨m.path.append update, value.abi.pc.trans m.link, value.abi.stack.trans m.sp,
    (value.abi.saved 1).trans m.output, update_keeps_outer m.sp m.context frame m.saved, ?_⟩
  have outcome := input_eq_of_components _ _ value.state.chain value.state.count value.state.tail
  rw [← m.context]
  exact outcome.trans (update_congr m.prefixed c.message m.fits c.payloadFits)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem throughUpdates {base : Addr} (c : StreamingCall base) (rights : ScopedPermissions c.scope c.cpu.mem) :
    ∃ out events, Streamed c out events := by
  obtain ⟨r⟩ := prefixReady c rights
  obtain ⟨events, first, path, value, frame⟩ := updateChild r.resources.admit r.subset r.fits
  obtain ⟨msg⟩ := messageReady c r rights path value frame
  obtain ⟨events, out, path, value, frame⟩ := updateChild msg.resources.admit msg.subset msg.fits
  exact ⟨out, _, finishStreaming msg path value frame⟩

end Crypto.Ed25519.Hash.RISCV64
