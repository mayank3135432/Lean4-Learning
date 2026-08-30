def apply2 (f : α → α) (a : α) : α := f (f a)

def apply2' (f : α → α) (a : α) : {b : α // b = f (f (a))} :=
    ⟨f (f a), by rfl⟩
