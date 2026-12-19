       TEMPLATE STACK.
      *> A stack of :T: records. COPY STACK OF <record> declares it,
      *> named <record>-STACK unless REPLACING ==:NAME:== BY ==...==.
      *> PUSH pushes the record, POP pops into it.
       DEFAULT :CAPACITY: 100.
       01 :NAME:.
          05 :NAME:-SIZE  PIC 9(8) COMP-5 VALUE 0.
             88 :NAME:-EMPTY VALUE 0.
          05 :NAME:-SLOT OCCURS :CAPACITY:.
             10 :NAME:-ITEM LIKE :T:.
       PROCEDURE.
       :NAME:-PUSH.
           IF :NAME:-SIZE >= :CAPACITY:
               DISPLAY "panic: push onto a full stack" UPON SYSERR
               MOVE 2 TO RETURN-CODE
               STOP RUN
           END-IF
           ADD 1 TO :NAME:-SIZE
           MOVE :T: TO :NAME:-ITEM (:NAME:-SIZE).
       :NAME:-POP.
           IF :NAME:-EMPTY
               DISPLAY "panic: pop from an empty stack" UPON SYSERR
               MOVE 2 TO RETURN-CODE
               STOP RUN
           END-IF
           MOVE :NAME:-ITEM (:NAME:-SIZE) TO :T:
           SUBTRACT 1 FROM :NAME:-SIZE.
       END TEMPLATE.
