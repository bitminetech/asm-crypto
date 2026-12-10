import Proofs.BlsG1Uncompress.X86AfterCubeCall
import Proofs.BlsG1Double.X86StandardAddSub

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (writeWords)

def addFamily (base : Val) : Family Unit where
  bytes := fun _ => Crypto.BlsFpAdd.StandardImage.x86Instructions
  address := fun _ => afterCubeTarget base .add
  decoder := fun _ => Crypto.P256.ModAdd.X86_64.decodeChunk
  form := fun _ => Crypto.P256.ModAdd.X86_64.LocalForm
  observes := fun _ => Crypto.P256.ModAdd.X86_64.dataAccesses
  observes_overlay _ := (Crypto.BlsG1Double.Standard.X86_64.family base).observes_overlay .add
  memory_effect form := (Crypto.BlsG1Double.Standard.X86_64.family base).memory_effect (.add form)
  platform form := (Crypto.BlsG1Double.Standard.X86_64.family base).platform (.add form)

theorem add_family_replay {base : Val} {rights : Authority} {s t : Cpu} {ops : List Instr} {events : List Event}
    (path : Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.StandardImage.x86Instructions
      (afterCubeTarget base .add) rights s ops events t) :
    LinkedReplay (addFamily base) rights s events t := by
  induction path with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step (family := addFamily base) (r := ()) live fetched form observed grants ih

open Crypto.BlsFpAdd.X86_64.Standard (EntryGrants EntryPublic Boundary entryMoves fullCode entry_path
  entry_public entry_serial)
open Crypto.Poly1305.X86_64 (CodeAuthority)

theorem paired_add_child {base : Val} {rightsA rightsB : Authority} (a b : Cpu)
    (pcA : a.rip = afterCubeTarget base .add) (pcB : b.rip = afterCubeTarget base .add)
    (codeA : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (afterCubeTarget base .add) a)
    (codeB : loaded Crypto.BlsFpAdd.StandardImage.x86Instructions (afterCubeTarget base .add) b)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (authorityA : CodeAuthority Crypto.BlsFpAdd.StandardImage.x86Instructions (afterCubeTarget base .add) rightsA)
    (authorityB : CodeAuthority Crypto.BlsFpAdd.StandardImage.x86Instructions (afterCubeTarget base .add) rightsB)
    (grantsA : EntryGrants (afterCubeTarget base .add) rightsA a)
    (grantsB : EntryGrants (afterCubeTarget base .add) rightsB b)
    (boundaryA : Boundary (execute entryMoves a)) (boundaryB : Boundary (execute entryMoves b))
    (same : EntryPublic a b) :
    let outA := execute fullCode a
    let outB := execute fullCode b
    ∃ events, LinkedReplay (addFamily base) rightsA a events outA ∧
      LinkedReplay (addFamily base) rightsB b events outB ∧
      (∀ s ∈ [a,b], let left := memoryWords s (s.regs.get .rdi)
        let right := memoryWords s (s.regs.get .rsi)
        let out := execute fullCode s
        byteView out.mem = writeWords (writeWords (byteView s.mem) (s.regs.get .rdx)
          (Crypto.BlsFpSub.addLimbs left right).1) (s.regs.get .rdx) (Crypto.BlsFpAdd.addResidues left right) ∧
        out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
        out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.regs.get .rax = 0#64) ∧ events.length ≤ 10000 := by
  obtain ⟨eventsA, pathA⟩ := entry_path pcA codeA liveA authorityA grantsA
  obtain ⟨eventsB, pathB⟩ := entry_path pcB codeB liveB authorityB grantsB
  have matched := entry_public pathA pathB liveA liveB same pcA
  rw [← matched] at pathB
  refine ⟨eventsA, add_family_replay pathA, add_family_replay pathB, ?_, by rw [pathA.event_count]; decide +kernel⟩
  intro s member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with atA | atB
  · rw [atA]; exact entry_serial a liveA boundaryA
  · rw [atB]; exact entry_serial b liveB boundaryB

end Crypto.BlsG1Uncompress.X86_64
