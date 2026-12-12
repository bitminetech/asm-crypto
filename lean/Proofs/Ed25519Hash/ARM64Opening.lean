import Proofs.Ed25519Hash.ARM64PrefixReplay
import Proofs.Ed25519Hash.ARM64Frame
import Proofs.Ed25519Hash.ARM64RegisterFrame

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation runDecoded loaded_fetch_of_fetch)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction)

def entered (s : State) := runDecoded wrapperEnter s
def described (s : State) := runDecoded wrapperHeader (entered s)
def copied (s : State) (words : Nat) := copyPrefix (described s) words
def initSite (s : State) (words : Nat) := runDecoded initArgs (copied s words)
def initEntry (p : LinkProfile) (s : State) (words : Nat) :=
  runDecoded [HashCall.init.instruction p] (initSite s words)

structure OpeningGrants (s : State) (words : Nat) : Prop where
  enter : EnterGrants s
  header : HeaderGrants (entered s)
  placement : PrefixPlacement (described s) words

structure InitEntryView (profile : LinkProfile) (base : BitVec 64) (s out : State) : Prop where
  pc : out.pc = base + shaBaseOffset profile + 112#64
  sp : out.sp = s.sp - 336#64
  context : out.readReg64 .x0 = out.sp
  lr : out.readReg64 .lr = base + 72#64
  message : out.readReg64 .x20 = s.readReg64 .x2
  digest : out.readReg64 .x19 = s.readReg64 .x3
  live : out.status = .Running
  unspilled : Unspilled s out

private theorem local_to_linked {code : List Instr}
    (okay : code.all Crypto.Poly1305.ARM64.localInstruction = true) :
    code.all linkedInstruction = true := by
  induction code with
  | nil => rfl
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at okay ⊢
    exact ⟨by simp [linkedInstruction, okay.1], ih okay.2⟩

set_option maxRecDepth 8000 in
theorem opening (profile : LinkProfile) (base : BitVec 64) (s : State) (words : Nat)
    (g : OpeningGrants s words) (pc : s.pc = base)
    (loaded : (linkedProgram profile base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedReplay s events (initEntry profile s words) ∧
      InitEntryView profile base s (initEntry profile s words) ∧ events.length = 14 + 4 * words := by
  have enterShape := enter_effect s g.enter
  have headerShape := header_effect (entered s) g.header
  have copyShape := prefix_effect (described s) words g.placement words le_rfl
  have enterPC : (entered s).pc = base + 16#64 := enterShape.1.trans (by rw [pc])
  have headerPC : (described s).pc = base + 48#64 := by
    change (runDecoded wrapperHeader (entered s)).pc = _
    rw [headerShape.1, enterPC, BitVec.add_assoc]
    rfl
  have copyPC : (copied s words).pc = base + 64#64 := by
    rw [copied, copyShape.pc, if_neg (Nat.lt_irrefl words), headerPC, BitVec.add_assoc]
    rfl
  have enteredLive : (entered s).status = .Running := enterShape.2.1.trans live
  have describedLive : (described s).status = .Running := headerShape.2.1.trans enteredLive
  have copiedLive : (copied s words).status = .Running := copyShape.status.trans describedLive
  obtain ⟨saveTrace, saveRun⟩ := fragment_replay (wrapper_decodes profile).1
    (by simpa using pc) loaded enteredLive
  have textAfterSave := saveRun.keeps_code (checkStraightLine_permitted (wrapper_decodes profile).1) loaded
  obtain ⟨headerTrace, headerRun⟩ := fragment_replay (wrapper_decodes profile).2.1 enterPC textAfterSave describedLive
  have textAfterHeader := headerRun.keeps_code (checkStraightLine_permitted (wrapper_decodes profile).2.1) textAfterSave
  obtain ⟨copyTrace, copyRun, copyCount⟩ := copyPrefix_replay profile base (described s)
    words words g.placement le_rfl textAfterHeader headerPC describedLive
  have textAfterCopy := copyRun.keeps_code (prefixInstructions_permitted words) textAfterHeader
  have argsShape := HashCall.init.arguments_effect (copied s words) base copyPC
  have argsLive : (initSite s words).status = .Running := argsShape.2.2.1.trans copiedLive
  obtain ⟨argsTrace, argsRun⟩ := fragment_replay (HashCall.init.arguments_decoded profile) copyPC textAfterCopy argsLive
  have afterArgs := argsRun.keeps_code (checkStraightLine_permitted (HashCall.init.arguments_decoded profile)) textAfterCopy
  have call := HashCall.init.linked profile base (initSite s words) argsShape.1 afterArgs argsLive
  have branch := HashCall.init.branch_effect profile base (initSite s words) argsShape.1
  refine ⟨_, (((LinkedReplay.from saveRun (local_to_linked (checkStraightLine_permitted (wrapper_decodes profile).1))).append
    (LinkedReplay.from headerRun (local_to_linked (checkStraightLine_permitted (wrapper_decodes profile).2.1)))).append
    (LinkedReplay.from copyRun (local_to_linked (prefixInstructions_permitted words)))).append
    ((LinkedReplay.from argsRun (local_to_linked (checkStraightLine_permitted (HashCall.init.arguments_decoded profile)))).append call),
    ?_, ?_⟩
  · constructor
    · exact branch.1
    · exact branch.2.1.trans (argsShape.2.1.trans
        (copyShape.stack.trans (headerShape.2.2.1.trans enterShape.2.2.1)))
    · exact branch.2.2.2.2.2.1.trans (argsShape.2.2.2.2.1.trans (argsShape.2.1.symm.trans branch.2.1.symm))
    · rw [show (initEntry profile s words).readReg64 .lr = (initSite s words).pc + 4#64 from branch.2.2.2.2.1,
          show (initSite s words).pc = base + 68#64 from argsShape.1, BitVec.add_assoc]
      rfl
    · exact (show (initEntry profile s words).readReg64 .x20 = (copied s words).readReg64 .x20 from rfl).trans
        (copyShape.message.trans (headerShape.2.2.2.2.2.2.2.1.trans enterShape.2.2.2.2.2.2.1))
    · exact (show (initEntry profile s words).readReg64 .x19 = (copied s words).readReg64 .x19 from rfl).trans
        (copyShape.output.trans (headerShape.2.2.2.2.2.2.1.trans enterShape.2.2.2.2.2.2.2))
    · exact branch.2.2.1.trans argsLive
    · exact ((enter_unspilled s).trans (header_unspilled (entered s))).trans
        ((copy_unspilled (described s) words).trans (handoff_unspilled .init profile (copied s words)))
  · have a := saveRun.event_count
    have b := headerRun.event_count
    have c := argsRun.event_count
    change saveTrace.length = 4 at a
    change headerTrace.length = 8 at b
    change argsTrace.length = 1 at c
    simp only [List.length_append, List.length_cons, List.length_nil, a, b, c, copyCount]
    omega

end Crypto.Ed25519.Hash.ARM64
