import Proofs.KzgRecoverCellsAndKzgProofs.ARMOuterCopy

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (Partial source)
open Factor (coeff)
attribute [local irreducible] run polynomial Vanishing.root key

structure Factored (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (hi : i < (absent v).size) (s : State) : Prop extends Anchor l v u ys i s where
  factor : residue s.mem (area l v .factor).base = encodeValue (Vanishing.root (key v i hi))

structure Loaded (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (hi : i < (absent v).size) (s : State) : Prop extends Factored l v u ys i hi s where
  digits : Holds l v (polynomial v i) s.mem

structure Shifted (l : Layout) (v : Input) (u : State) (ys : List CosetEvals)
    (i : Nat) (hi : i < (absent v).size) (s : State) : Prop extends Factored l v u ys i hi s where
  partials : Partial l v (polynomial v i) (Vanishing.root (key v i hi)) i s.mem

variable {hi : i < (absent v).size}

theorem Anchor.read (a : Anchor l v u ys i s) (d : Holds l v (polynomial v i) s.mem)
    (h : Copy .root c (source l v (key v i hi)).base (area l v .factor).base s log t) :
    Loaded l v u ys i hi t ∧ t.pc = c.base + 524#64 := by
  have r := a.data.table.room
  have size := Short.size hi.le
  have lim := Short.absent_size r.ready
  obtain ⟨value,f⟩ := Short.readRoot r a.data.reduced (copied h (Short.sourceFits r _))
  exact ⟨⟨⟨a.change (keep h) f (.inr rfl),value⟩,d.keep r (by omega) f (by decide)⟩,h.pc⟩

theorem Loaded.args (a : Loaded l v u ys i hi s) (pc : s.pc = c.base + 524#64) :
    Loaded l v u ys i hi (run .lead s) ∧
    Args c .lead (digit l v i).base (digit l v (i+1)).base (run .lead s) := by
  obtain ⟨k,m,addr⟩ := a.toAnchor.lead pc
  exact ⟨⟨⟨k,by rw [m];exact a.factor⟩,by rw [m];exact a.digits⟩,addr⟩

theorem Loaded.shift (a : Loaded l v u ys i hi s)
    (h : Copy .lead c (digit l v i).base (digit l v (i+1)).base s log t) :
    Shifted l v u ys i hi t ∧ t.pc = c.base + 552#64 := by
  have r := a.data.table.room
  have lt := Nat.lt_of_lt_of_le hi (Short.absent_size r.ready)
  obtain ⟨values,f⟩ := Short.lead (x := Vanishing.root (key v i hi)) r lt (Short.size hi.le) a.digits
    (copied h (Short.leadFits r lt))
  exact ⟨⟨⟨a.toAnchor.change (keep h) f (.inl rfl),
    (Short.scalar r f (b := .factor) (by decide) rfl).trans a.factor⟩,values⟩,h.pc⟩

#print axioms Anchor.read
#print axioms Loaded.args
#print axioms Loaded.shift
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Factors
